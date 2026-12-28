/* SPDX-License-Identifier: Apache-2.0 */
// Measures single Linux calls against the rules, with the user's own rights: files, descriptors, pipes, epoll, locks and writev.
// gcc -O1 -Wall -Wextra -o m fd.c && ./m     Run it in an empty folder. The output on a GB10 stands beside it.
// Exit code 0: all as the rules say. "--": not measured. An agreement here is no proof that a rule is complete.
// Rules: Read.lean, Write.lean, Close.lean, Openat.lean, Fd.lean and Fstat.lean in OSWitness/Linux/Calls.
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/epoll.h>
#include <sys/eventfd.h>
#include <sys/mman.h>
#include <sys/resource.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/time.h>
#include <sys/uio.h>
#include <sys/wait.h>
#include <unistd.h>

typedef unsigned long ul;
typedef unsigned int ui;

#define NR_GETCWD        17
#define NR_EVENTFD2      19
#define NR_EPOLL_CREATE1 20
#define NR_EPOLL_CTL     21
#define NR_EPOLL_PWAIT   22
#define NR_DUP           23
#define NR_FCNTL         25
#define NR_FACCESSAT     48
#define NR_OPENAT        56
#define NR_CLOSE         57
#define NR_PIPE2         59
#define NR_GETDENTS64    61
#define NR_LSEEK         62
#define NR_READ          63
#define NR_WRITE         64
#define NR_WRITEV        66
#define NR_READLINKAT    78
#define NR_NEWFSTATAT    79
#define NR_FSTAT         80
#define NR_SHUTDOWN      210

#define F_GETOWNER_UIDS  17
#define F_GET_RW_HINT    1035
#define F_GET_FILE_RW_HINT 1037
#define F_ADD_SEALS      1033
#define F_GET_SEALS      1034

#define HI (1UL << 32)
#define ALL32 0xffffffffUL

static long sc6(long n, ul a0, ul a1, ul a2, ul a3, ul a4, ul a5) {
  register long x8 asm("x8") = n;
  register ul x0 asm("x0") = a0, x1 asm("x1") = a1, x2 asm("x2") = a2;
  register ul x3 asm("x3") = a3, x4 asm("x4") = a4, x5 asm("x5") = a5;
  asm volatile("svc 0"
               : "+r"(x0)
               : "r"(x8), "r"(x1), "r"(x2), "r"(x3), "r"(x4), "r"(x5)
               : "memory", "cc");
  return (long)x0;
}

static int bad;
static void ck(const char *w, int ok, long got) {
  printf("%s %-72s %ld\n", ok ? "ok " : "BAD", w, got);
  bad += !ok;
}
static void skip(const char *w, const char *why, long got) {
  printf("--  %-72s %s (%ld)\n", w, why, got);
}

static void gfill(unsigned char *buf, size_t total) {
  memset(buf, 0xA5, total);
}
static int gok(const unsigned char *buf, size_t pre, size_t len, size_t post) {
  for (size_t i = 0; i < pre; i++) if (buf[i] != 0xA5) return 0;
  for (size_t i = 0; i < post; i++) if (buf[pre + len + i] != 0xA5) return 0;
  return 1;
}

static void noop_h(int s) { (void)s; }

static int pend(int s) {
  sigset_t p;
  sigemptyset(&p);
  if (sigpending(&p) < 0) return -errno;
  int m = sigismember(&p, s);
  if (m < 0) return -errno;
  return m;
}

static int pend_snap(sigset_t *out) {
  sigemptyset(out);
  return sigpending(out) == 0;
}

static int pend_same_except(const sigset_t *a, const sigset_t *b, int ex1, int ex2) {
  for (int s = 1; s < NSIG; s++) {
    if (s == ex1 || s == ex2) continue;
    int ma = sigismember(a, s), mb = sigismember(b, s);
    if (ma < 0 || mb < 0 || ma != mb) return 0;
  }
  return 1;
}

static int pend_same(const sigset_t *a, const sigset_t *b) {
  return pend_same_except(a, b, 0, 0);
}

static void drain_sig(int s) {
  sigset_t m;
  struct timespec ts = {0, 0};
  sigemptyset(&m);
  sigaddset(&m, s);
  for (;;) {
    int r = sigtimedwait(&m, NULL, &ts);
    if (r == s) continue;
    if (r < 0 && errno == EINTR) continue;
    break;
  }
}

static int block_sig(int s) {
  sigset_t m;
  sigemptyset(&m);
  sigaddset(&m, s);
  if (sigprocmask(SIG_BLOCK, &m, NULL) < 0) return -errno;
  struct sigaction sa;
  memset(&sa, 0, sizeof(sa));
  sa.sa_handler = SIG_DFL;
  sigemptyset(&sa.sa_mask);
  if (sigaction(s, &sa, NULL) < 0) return -errno;
  drain_sig(s);
  return 0;
}

static int arm_eintr_timer(void) {
  sigset_t a;
  sigemptyset(&a);
  sigaddset(&a, SIGALRM);
  if (sigprocmask(SIG_UNBLOCK, &a, NULL) < 0) return -errno;
  struct sigaction sa;
  memset(&sa, 0, sizeof(sa));
  sa.sa_handler = noop_h;
  sigemptyset(&sa.sa_mask);
  if (sigaction(SIGALRM, &sa, NULL) < 0) return -errno;
  struct itimerval it = { {0, 50000}, {0, 50000} };
  if (setitimer(ITIMER_REAL, &it, NULL) < 0) return -errno;
  return 0;
}

static void disarm_eintr_timer(void) {
  struct itimerval it = { {0, 0}, {0, 0} };
  setitimer(ITIMER_REAL, &it, NULL);
}

static void child(const char *name, int (*f)(void)) {
  fflush(stdout);
  pid_t c = fork();
  if (c < 0) { skip(name, "fork failed", -errno); return; }
  if (!c) {
    bad = 0;
    sigset_t a;
    sigemptyset(&a);
    sigaddset(&a, SIGALRM);
    sigprocmask(SIG_UNBLOCK, &a, NULL);
    struct sigaction sa;
    memset(&sa, 0, sizeof(sa));
    sa.sa_handler = SIG_DFL;
    sigemptyset(&sa.sa_mask);
    sigaction(SIGALRM, &sa, NULL);
    alarm(5);
    int r = f();
    if (r < 0) r = 1;
    fflush(stdout);
    _exit(r > 125 ? 125 : r);
  }
  int st = 0;
  pid_t waited;
  do { waited = waitpid(c, &st, 0); } while (waited < 0 && errno == EINTR);
  if (waited < 0) { ck(name, 0, -errno); return; }
  if (WIFEXITED(st)) {
    int n = WEXITSTATUS(st);
    if (n) printf("--  %s child reported %d failure(s) or setup error\n", name, n);
    bad += n;
  } else {
    ck(name, 0, WIFSIGNALED(st) ? -WTERMSIG(st) : st);
  }
}

static int lowest_free_fd(int base) {
  for (int fd = base; fd < 1024; fd++) {
    if (fcntl(fd, F_GETFD) < 0 && errno == EBADF) return fd;
  }
  return -1;
}

static int closed_fd(void) {
  int fd = lowest_free_fd(100);
  if (fd < 0) fd = lowest_free_fd(0);
  if (fd < 0) { ck("find closed fd", 0, -1); return 999; }
  return fd;
}

static rlim_t choose_nofile_target(const struct rlimit *rl) {
  int mf = lowest_free_fd(0);
  rlim_t target = (mf >= 0 && mf + 8 > 16) ? (rlim_t)(mf + 8) : 16;
  if (target > 256) target = 256;
  if (rl->rlim_max != RLIM_INFINITY && target > rl->rlim_max) target = rl->rlim_max;
  return target;
}

static char tmpdir[128];

static void setup_tmp(void) {
  snprintf(tmpdir, sizeof(tmpdir), "fd_tmp_%ld", (long)getpid());
  if (mkdir(tmpdir, 0700) < 0) { perror("mkdir"); _exit(2); }
}

static void pjoin(char *out, size_t sz, const char *rel) {
  snprintf(out, sz, "%s/%s", tmpdir, rel);
}

static int open_src_fd(void) {
  char p[256];
  pjoin(p, sizeof(p), "reg");
  return open(p, O_RDONLY);
}

static void make_file(const char *rel, const char *data, mode_t mode) {
  char p[256];
  pjoin(p, sizeof(p), rel);
  int fd = open(p, O_WRONLY | O_CREAT | O_TRUNC, 0600);
  if (fd < 0) { perror(p); _exit(2); }
  size_t n = strlen(data);
  if (n && write(fd, data, n) != (ssize_t)n) { perror("write"); _exit(2); }
  close(fd);
  if (chmod(p, mode) < 0) { perror("chmod"); _exit(2); }
}

static void cleanup_tmp(void) {
  char p[256];
  pjoin(p, sizeof(p), "noaccess_dir"); chmod(p, 0700);
  pjoin(p, sizeof(p), "noaccess_dir/inside"); unlink(p);
  pjoin(p, sizeof(p), "noaccess_dir"); rmdir(p);
  pjoin(p, sizeof(p), "noaccess_file"); chmod(p, 0600); unlink(p);
  pjoin(p, sizeof(p), "ro_file"); chmod(p, 0600); unlink(p);
  pjoin(p, sizeof(p), "reg"); unlink(p);
  pjoin(p, sizeof(p), "created"); unlink(p);
  pjoin(p, sizeof(p), "fsize_file"); unlink(p);
  pjoin(p, sizeof(p), "lock_file"); unlink(p);
  pjoin(p, sizeof(p), "fifo"); unlink(p);
  pjoin(p, sizeof(p), "sym"); unlink(p);
  pjoin(p, sizeof(p), "loopA"); unlink(p);
  pjoin(p, sizeof(p), "loopB"); unlink(p);
  pjoin(p, sizeof(p), "subdir/a"); unlink(p);
  pjoin(p, sizeof(p), "subdir/b"); unlink(p);
  pjoin(p, sizeof(p), "subdir"); rmdir(p);
  pjoin(p, sizeof(p), "unlinked_dir"); rmdir(p);
  pjoin(p, sizeof(p), "notify_dir/f"); unlink(p);
  pjoin(p, sizeof(p), "notify_dir/s"); unlink(p);
  pjoin(p, sizeof(p), "notify_dir"); rmdir(p);
  rmdir(tmpdir);
}

// ---------- 1. openat (Openat.lean: openatRow) ----------
static int child_openat_emfile(void) {
  bad = 0;
  struct rlimit rl;
  if (getrlimit(RLIMIT_NOFILE, &rl) < 0) { ck("openat EMFILE getrlimit", 0, -errno); return bad; }
  int fds[256], cnt = 0, hit = 0;
  rlim_t target = choose_nofile_target(&rl);
  struct rlimit nl = { target, rl.rlim_max };
  if (setrlimit(RLIMIT_NOFILE, &nl) < 0) { skip("openat EMFILE", "setrlimit refused", -errno); return 0; }
  char p[256]; pjoin(p, sizeof(p), "reg");
  while (cnt < 256) {
    long v = sc6(NR_OPENAT, (ul)(ui)AT_FDCWD, (ul)p, O_RDONLY, 0, 0, 0);
    if (v < 0) {
      // Openat.lean: openatRow, ErrIn openatErrnos (EMFILE)
      ck("openat at RLIMIT_NOFILE: EMFILE", v == -EMFILE, v);
      hit = 1;
      break;
    }
    fds[cnt++] = (int)v;
  }
  if (!hit) ck("openat at RLIMIT_NOFILE: EMFILE", 0, cnt);
  for (int i = 0; i < cnt; i++) close(fds[i]);
  return bad;
}

static int child_openat_eintr(void) {
  bad = 0;
  char p[256]; pjoin(p, sizeof(p), "fifo");
  int tr = arm_eintr_timer();
  if (tr < 0) { ck("openat EINTR timer setup", 0, tr); return bad; }
  // Openat.lean: openatRow, ErrIn openatErrnos (EINTR on blocking FIFO)
  long v = sc6(NR_OPENAT, (ul)(ui)AT_FDCWD, (ul)p, O_RDONLY, 0, 0, 0);
  disarm_eintr_timer();
  ck("openat blocking FIFO interrupted: EINTR", v == -EINTR, v);
  return bad;
}

static int child_openat_sigio(void) {
  bad = 0;
  char nd[256], nf[256];
  pjoin(nd, sizeof(nd), "notify_dir");
  pjoin(nf, sizeof(nf), "notify_dir/f");
  int dfd = open(nd, O_RDONLY | O_DIRECTORY);
  if (dfd < 0) { ck("openat SIGIO open dir", 0, -errno); return bad; }
  int br = block_sig(SIGIO);
  if (br < 0) { ck("openat SIGIO block", 0, br); close(dfd); return bad; }
  if (fcntl(dfd, F_NOTIFY, DN_ACCESS | DN_CREATE | DN_MULTISHOT) < 0) {
    skip("openat F_NOTIFY SIGIO", "F_NOTIFY refused", -errno);
    close(dfd); return 0;
  }
  int exp = lowest_free_fd(0);
  sigset_t pb, pa;
  int sb = pend_snap(&pb);
  // Openat.lean: openatRow, openatInstall lowest free fd, andThen allows SIGIO (29)
  long fd = sc6(NR_OPENAT, (ul)(ui)AT_FDCWD, (ul)nf, O_RDONLY, 0, 0, 0);
  int sa = pend_snap(&pa);
  int p = pend(SIGIO);
  ck("openat in F_NOTIFY dir returns lowest free fd", exp >= 0 && fd == exp, fd);
  // Openat.lean: openatRow allows SentThr/SentProc 29 (SIGIO) or unchanged; measured 0 here
  ck("  openat SIGIO pending (measured 0) and others unchanged",
     sb && sa && pend_same_except(&pb, &pa, SIGIO, 0) && p == 0, p);
  if (fd >= 0) close((int)fd);
  close(dfd);
  return bad;
}

static void t_openat(void) {
  char p[256], p2[256], longp[4200];
  pjoin(p, sizeof(p), "reg");
  int dfd = open(tmpdir, O_RDONLY | O_DIRECTORY);
  if (dfd < 0) { perror("open tmpdir"); _exit(2); }

  // Lowest free fd with gap: open f1, f2, close f1 -> openat must return f1
  int f1 = open(p, O_RDONLY), f2 = open(p, O_RDONLY);
  ck("openat gap setup", f1 >= 0 && f2 >= 0, f1 < 0 ? f1 : f2);
  if (f1 >= 0) close(f1);
  // Openat.lean: openatInstall, lowest free fd
  long v = sc6(NR_OPENAT, (ul)(ui)AT_FDCWD, (ul)p, O_RDONLY, 0, 0, 0);
  ck("openat(O_RDONLY) returns lowest free fd", f1 >= 0 && v == f1, v);
  char buf[8];
  // Openat.lean: openReadable(O_RDONLY)=true, openWritable(O_RDONLY)=false
  long r = sc6(NR_READ, (ul)v, (ul)buf, 4, 0, 0, 0);
  ck("  O_RDONLY fd is readable", r == 4, r);
  r = sc6(NR_WRITE, (ul)v, (ul)"x", 1, 0, 0, 0);
  ck("  O_RDONLY fd is not writable (EBADF)", r == -EBADF, r);
  if (v >= 0) close((int)v);
  if (f2 >= 0) close(f2);

  // Openat.lean: openFlags reads low 32 bits; upper bits ignored
  int exp = lowest_free_fd(0);
  v = sc6(NR_OPENAT, (ul)(ui)dfd | HI, (ul)"reg", O_RDONLY | HI, 0, 0, 0);
  ck("openat(dirfd|HI, O_RDONLY|HI): lowest free fd", exp >= 0 && v == exp, v);
  if (v >= 0) {
    r = sc6(NR_READ, (ul)v, (ul)buf, 4, 0, 0, 0);
    ck("  O_RDONLY|HI fd is readable", r == 4, r);
    r = sc6(NR_WRITE, (ul)v, (ul)"x", 1, 0, 0, 0);
    ck("  O_RDONLY|HI fd is not writable (EBADF)", r == -EBADF, r);
    close((int)v);
  }

  // Openat.lean: openReadable(O_WRONLY)=false, openWritable(O_WRONLY)=true
  exp = lowest_free_fd(0);
  v = sc6(NR_OPENAT, (ul)(ui)dfd, (ul)"reg", O_WRONLY | HI, 0, 0, 0);
  ck("openat(O_WRONLY|HI): lowest free fd", exp >= 0 && v == exp, v);
  if (v >= 0) {
    r = sc6(NR_READ, (ul)v, (ul)buf, 4, 0, 0, 0);
    ck("  O_WRONLY fd is not readable (EBADF)", r == -EBADF, r);
    r = sc6(NR_WRITE, (ul)v, (ul)"a", 1, 0, 0, 0);
    ck("  O_WRONLY fd is writable", r == 1, r);
    close((int)v);
  }

  // Openat.lean: openReadable(O_RDWR)=true, openWritable(O_RDWR)=true
  exp = lowest_free_fd(0);
  v = sc6(NR_OPENAT, (ul)(ui)dfd, (ul)"reg", O_RDWR, 0, 0, 0);
  ck("openat(O_RDWR): lowest free fd", exp >= 0 && v == exp, v);
  if (v >= 0) {
    r = sc6(NR_READ, (ul)v, (ul)buf, 1, 0, 0, 0);
    ck("  O_RDWR fd is readable", r == 1, r);
    r = sc6(NR_WRITE, (ul)v, (ul)"b", 1, 0, 0, 0);
    ck("  O_RDWR fd is writable", r == 1, r);
    close((int)v);
  }

  // Openat.lean: openReadable(O_PATH|O_RDWR)=false, openWritable(O_PATH|O_RDWR)=false
  exp = lowest_free_fd(0);
  v = sc6(NR_OPENAT, (ul)(ui)dfd, (ul)"reg", O_PATH | O_RDWR | HI, 0, 0, 0);
  ck("openat(O_PATH|O_RDWR|HI): lowest free fd", exp >= 0 && v == exp, v);
  if (v >= 0) {
    r = sc6(NR_READ, (ul)v, (ul)buf, 1, 0, 0, 0);
    ck("  O_PATH|O_RDWR fd is not readable (EBADF)", r == -EBADF, r);
    r = sc6(NR_WRITE, (ul)v, (ul)"c", 1, 0, 0, 0);
    ck("  O_PATH|O_RDWR fd is not writable (EBADF)", r == -EBADF, r);
    close((int)v);
  }

  // Openat.lean: flags % 4 == 3 => openReadable=false, openWritable=false
  exp = lowest_free_fd(0);
  v = sc6(NR_OPENAT, (ul)(ui)dfd, (ul)"reg", 3, 0, 0, 0);
  ck("openat(flags=3 O_ACCMODE): lowest free fd", exp >= 0 && v == exp, v);
  if (v >= 0) {
    r = sc6(NR_READ, (ul)v, (ul)buf, 1, 0, 0, 0);
    ck("  flags=3 fd is not readable (EBADF)", r == -EBADF, r);
    r = sc6(NR_WRITE, (ul)v, (ul)"d", 1, 0, 0, 0);
    ck("  flags=3 fd is not writable (EBADF)", r == -EBADF, r);
    close((int)v);
  }

  // Openat.lean: O_CREAT
  exp = lowest_free_fd(0);
  v = sc6(NR_OPENAT, (ul)(ui)dfd, (ul)"created", O_CREAT | O_EXCL | O_RDWR, 0600, 0, 0);
  ck("openat(O_CREAT|O_EXCL) new file: lowest free fd", exp >= 0 && v == exp, v);
  if (v >= 0) close((int)v);

  // Openat.lean: ErrIn openatErrnos
  v = sc6(NR_OPENAT, (ul)(ui)dfd, (ul)"created", O_CREAT | O_EXCL | O_RDWR, 0600, 0, 0);
  ck("openat(O_CREAT|O_EXCL) existing: EEXIST", v == -EEXIST, v);

  v = sc6(NR_OPENAT, (ul)(ui)dfd, (ul)"missing_file", O_RDONLY, 0, 0, 0);
  ck("openat missing: ENOENT", v == -ENOENT, v);

  v = sc6(NR_OPENAT, (ul)closed_fd(), (ul)"reg", O_RDONLY, 0, 0, 0);
  ck("openat bad dirfd: EBADF", v == -EBADF, v);

  v = sc6(NR_OPENAT, (ul)(ui)dfd, (ul)"subdir", O_WRONLY, 0, 0, 0);
  ck("openat dir O_WRONLY: EISDIR", v == -EISDIR, v);

  v = sc6(NR_OPENAT, (ul)(ui)dfd, (ul)"reg", O_RDONLY | O_DIRECTORY, 0, 0, 0);
  ck("openat file O_DIRECTORY: ENOTDIR", v == -ENOTDIR, v);

  v = sc6(NR_OPENAT, (ul)(ui)dfd, (ul)"reg/sub", O_RDONLY, 0, 0, 0);
  ck("openat file as dir component: ENOTDIR", v == -ENOTDIR, v);

  v = sc6(NR_OPENAT, (ul)(ui)dfd, 8, O_RDONLY, 0, 0, 0);
  ck("openat bad path addr: EFAULT", v == -EFAULT, v);

  memset(longp, 'a', 4150); longp[4150] = 0;
  v = sc6(NR_OPENAT, (ul)(ui)dfd, (ul)longp, O_RDONLY, 0, 0, 0);
  ck("openat path > PATH_MAX: ENAMETOOLONG", v == -ENAMETOOLONG, v);

  v = sc6(NR_OPENAT, (ul)(ui)dfd, (ul)"loopA", O_RDONLY, 0, 0, 0);
  ck("openat symlink loop: ELOOP", v == -ELOOP, v);

  v = sc6(NR_OPENAT, (ul)(ui)dfd, (ul)"sym", O_RDONLY | O_NOFOLLOW, 0, 0, 0);
  ck("openat symlink O_NOFOLLOW: ELOOP", v == -ELOOP, v);

  v = sc6(NR_OPENAT, (ul)(ui)dfd, (ul)"noaccess_file", O_RDONLY, 0, 0, 0);
  ck("openat mode 0000 file: EACCES", v == -EACCES, v);

  v = sc6(NR_OPENAT, (ul)(ui)dfd, (ul)"fifo", O_WRONLY | O_NONBLOCK, 0, 0, 0);
  ck("openat FIFO O_WRONLY|O_NONBLOCK no reader: ENXIO", v == -ENXIO, v);

  v = sc6(NR_OPENAT, (ul)(ui)dfd, (ul)"subdir", O_TMPFILE | O_RDONLY, 0600, 0, 0);
  ck("openat O_TMPFILE|O_RDONLY: EINVAL", v == -EINVAL, v);

  v = sc6(NR_OPENAT, (ul)(ui)AT_FDCWD, (ul)"/proc/self/exe", O_WRONLY, 0, 0, 0);
  ck("openat own executable O_WRONLY: ETXTBSY", v == -ETXTBSY, v);

  skip("openat O_TMPFILE on unsupported filesystem", "requires another filesystem", 0);

  pjoin(p2, sizeof(p2), "created"); unlink(p2);
  close(dfd);

  child("openat EMFILE", child_openat_emfile);
  child("openat EINTR", child_openat_eintr);
  child("openat SIGIO", child_openat_sigio);
}

// ---------- 2. close (Close.lean: closeRow) ----------
static int child_close_sigio(void) {
  bad = 0;
  int p[2];
  if (pipe(p) < 0) { ck("close SIGIO pipe", 0, -errno); return bad; }
  int br = block_sig(SIGIO);
  if (br < 0) { ck("close SIGIO block", 0, br); close(p[0]); close(p[1]); return bad; }
  if (fcntl(p[1], F_SETOWN, getpid()) < 0 || fcntl(p[1], F_SETFL, O_ASYNC) < 0) {
    skip("close O_ASYNC SIGIO", "F_SETOWN/O_ASYNC refused", -errno);
    close(p[0]); close(p[1]); return 0;
  }
  sigset_t pb, pa;
  int sb = pend_snap(&pb);
  // Close.lean: closeRow allows SIGIO (29) pending afterwards
  long v = sc6(NR_CLOSE, (ul)p[0], 0, 0, 0, 0, 0);
  int sa = pend_snap(&pa);
  int ps = pend(SIGIO);
  ck("close read end with O_ASYNC on write end: 0", v == 0, v);
  ck("  close SIGIO pending (measured 1) and others unchanged",
     sb && sa && pend_same_except(&pb, &pa, SIGIO, 0) && ps == 1, ps);
  close(p[1]);
  return bad;
}

static void t_close(void) {
  char p[256]; pjoin(p, sizeof(p), "reg");
  int fd = open(p, O_RDONLY);
  ck("close setup open", fd >= 0, fd);
  // Close.lean: closeRow, ok => v=0, dropFd fd
  long v = sc6(NR_CLOSE, (ul)fd, 0, 0, 0, 0, 0);
  ck("close(open fd): 0", v == 0, v);
  // Close.lean: closeRow, err => n = EBADF when fd = none
  v = sc6(NR_CLOSE, (ul)fd, 0, 0, 0, 0, 0);
  ck("close(already closed fd): EBADF", v == -EBADF, v);
  v = sc6(NR_CLOSE, ALL32, 0, 0, 0, 0, 0);
  ck("close(-1): EBADF", v == -EBADF, v);

  // Close.lean: fdArg reads low 32 bits
  fd = open(p, O_RDONLY);
  ck("close HI setup open", fd >= 0, fd);
  v = sc6(NR_CLOSE, (ul)fd | HI, 0, 0, 0, 0, 0);
  ck("close(fd|HI): 0", v == 0, v);
  v = sc6(NR_CLOSE, (ul)fd, 0, 0, 0, 0, 0);
  ck("  close(fd) after close(fd|HI): EBADF", v == -EBADF, v);

  child("close SIGIO", child_close_sigio);
}

// ---------- 3. read (Read.lean: readRow) ----------
static int child_read_eintr(void) {
  bad = 0;
  int p[2]; if (pipe(p) < 0) { ck("read EINTR pipe", 0, -errno); return bad; }
  int tr = arm_eintr_timer();
  if (tr < 0) { ck("read EINTR timer setup", 0, tr); close(p[0]); close(p[1]); return bad; }
  unsigned char buf[128]; gfill(buf, sizeof(buf));
  // Read.lean: readRow, outRead (EINTR in anyErrno), guard bytes untouched
  long v = sc6(NR_READ, (ul)p[0], (ul)(buf + 32), 16, 0, 0, 0);
  disarm_eintr_timer();
  ck("read empty pipe interrupted: EINTR", v == -EINTR, v);
  ck("  guard bytes around buf untouched", gok(buf, 32, 16, 80), 0);
  close(p[0]); close(p[1]);
  return bad;
}

static int child_read_sigio(void) {
  bad = 0;
  int p[2]; if (pipe(p) < 0) { ck("read SIGIO pipe", 0, -errno); return bad; }
  if (write(p[1], "abcd", 4) != 4) { ck("read SIGIO write", 0, -errno); close(p[0]); close(p[1]); return bad; }
  int br = block_sig(SIGIO);
  if (br < 0) { ck("read SIGIO block", 0, br); close(p[0]); close(p[1]); return bad; }
  if (fcntl(p[1], F_SETOWN, getpid()) < 0 || fcntl(p[1], F_SETFL, O_ASYNC) < 0) {
    skip("read O_ASYNC SIGIO", "F_SETOWN/O_ASYNC refused", -errno);
    close(p[0]); close(p[1]); return 0;
  }
  char b[8];
  sigset_t pb, pa;
  int sb = pend_snap(&pb);
  // Read.lean: readRow, andThen allows SIGIO (29)
  long v = sc6(NR_READ, (ul)p[0], (ul)b, 4, 0, 0, 0);
  int sa = pend_snap(&pa);
  int ps = pend(SIGIO);
  ck("read pipe with O_ASYNC on write end: 4", v == 4, v);
  ck("  read SIGIO pending (measured 1) and others unchanged",
     sb && sa && pend_same_except(&pb, &pa, SIGIO, 0) && ps == 1, ps);
  close(p[0]); close(p[1]);
  return bad;
}

static void t_read(void) {
  char p[256]; pjoin(p, sizeof(p), "reg");
  int fd = open(p, O_RDONLY);
  unsigned char buf[128];

  // Read.lean: readRow, outRead 1 2 => n <= count, writes within [buf, buf+count)
  gfill(buf, sizeof(buf));
  long v = sc6(NR_READ, (ul)fd, (ul)(buf + 32), 4, 0, 0, 0);
  ck("read(reg, 4): 4", v == 4, v);
  ck("  guard bytes around [buf, buf+4) untouched", gok(buf, 32, 4, sizeof(buf) - 36), 0);

  // Read.lean: fdArg reads low 32 bits
  gfill(buf, sizeof(buf));
  v = sc6(NR_READ, (ul)fd | HI, (ul)(buf + 32), 64, 0, 0, 0);
  ck("read(fd|HI, 64) remaining bytes: 18", v == 18, v);
  ck("  guard bytes around [buf, buf+64) untouched", gok(buf, 32, 64, sizeof(buf) - 96), 0);

  // Read.lean: EOF returns 0
  v = sc6(NR_READ, (ul)fd, (ul)(buf + 32), 16, 0, 0, 0);
  ck("read at EOF: 0", v == 0, v);

  // Read.lean: count=0 on readable fd
  v = sc6(NR_READ, (ul)fd, (ul)(buf + 32), 0, 0, 0, 0);
  ck("read count=0 on readable fd: 0", v == 0, v);
  close(fd);

  // Read.lean: ok requires d.readable = true
  int wfd = open(p, O_WRONLY);
  v = sc6(NR_READ, (ul)wfd, (ul)(buf + 32), 4, 0, 0, 0);
  ck("read on O_WRONLY fd (count=4): EBADF", v == -EBADF, v);
  v = sc6(NR_READ, (ul)wfd, (ul)(buf + 32), 0, 0, 0, 0);
  ck("read on O_WRONLY fd (count=0): EBADF", v == -EBADF, v);
  close(wfd);

  int pfd = open(p, O_PATH);
  v = sc6(NR_READ, (ul)pfd, (ul)(buf + 32), 4, 0, 0, 0);
  ck("read on O_PATH fd (count=4): EBADF", v == -EBADF, v);
  v = sc6(NR_READ, (ul)pfd, (ul)(buf + 32), 0, 0, 0, 0);
  ck("read on O_PATH fd (count=0): EBADF", v == -EBADF, v);
  close(pfd);

  v = sc6(NR_READ, (ul)closed_fd(), (ul)(buf + 32), 4, 0, 0, 0);
  ck("read on closed fd: EBADF", v == -EBADF, v);

  int dfd = open(tmpdir, O_RDONLY | O_DIRECTORY);
  v = sc6(NR_READ, (ul)dfd, (ul)(buf + 32), 16, 0, 0, 0);
  ck("read on directory: EISDIR", v == -EISDIR, v);
  close(dfd);

  fd = open(p, O_RDONLY);
  v = sc6(NR_READ, (ul)fd, 8, 4, 0, 0, 0);
  ck("read to bad address: EFAULT", v == -EFAULT, v);
  close(fd);

  // Partial fault test: [mem+ps-16, mem+ps+16) where second page is PROT_NONE
  long ps = sysconf(_SC_PAGESIZE);
  if (ps <= 0 || ps > 65536) {
    ck("read partial-fault page size", 0, ps);
  } else {
    unsigned char *pg = mmap(NULL, (size_t)ps * 2, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (pg == MAP_FAILED) {
      ck("read partial-fault mmap", 0, -errno);
    } else {
      int mp = mprotect(pg + ps, (size_t)ps, PROT_NONE);
      int zfd = open("/dev/zero", O_RDONLY);
      if (mp < 0 || zfd < 0) {
        ck("read partial-fault setup", 0, mp < 0 ? -errno : zfd);
      } else {
        memset(pg, 0xA5, (size_t)ps);
        // Read.lean: outRead allows short ok (<=32) or EFAULT, writes confined to [buf, buf+32)
        v = sc6(NR_READ, (ul)zfd, (ul)(pg + ps - 16), 32, 0, 0, 0);
        int z_ok = 1;
        for (int i = 0; i < 16; i++) if (pg[ps - 16 + i] != 0) z_ok = 0;
        ck("read /dev/zero crossing into PROT_NONE: 16 zero bytes", v == 16 && z_ok, v);
        int pre_ok = 1;
        for (long i = 0; i < ps - 16; i++) if (pg[i] != 0xA5) pre_ok = 0;
        ck("  bytes before partial-fault buf untouched", pre_ok, pre_ok);
      }
      if (zfd >= 0) close(zfd);
      munmap(pg, (size_t)ps * 2);
    }
  }

  int pp[2]; if (pipe2(pp, O_NONBLOCK) == 0) {
    v = sc6(NR_READ, (ul)pp[0], (ul)(buf + 32), 4, 0, 0, 0);
    ck("read empty nonblocking pipe: EAGAIN", v == -EAGAIN, v);
    close(pp[0]); close(pp[1]);
  }

  child("read EINTR", child_read_eintr);
  child("read SIGIO", child_read_sigio);
}

// ---------- 4. dup (Fd.lean: dupRow) ----------
static int child_dup_emfile(void) {
  bad = 0;
  int src = open_src_fd();
  if (src < 0) { ck("dup EMFILE open", 0, -errno); return bad; }
  struct rlimit rl; if (getrlimit(RLIMIT_NOFILE, &rl) < 0) { ck("dup EMFILE getrlimit", 0, -errno); close(src); return bad; }
  rlim_t target = choose_nofile_target(&rl);
  struct rlimit nl = { target, rl.rlim_max };
  if (setrlimit(RLIMIT_NOFILE, &nl) < 0) { skip("dup EMFILE", "setrlimit refused", -errno); close(src); return 0; }
  int fds[256], cnt = 0, hit = 0;
  while (cnt < 256) {
    long v = sc6(NR_DUP, (ul)src, 0, 0, 0, 0, 0);
    if (v < 0) {
      // Fd.lean: dupRow, ErrIn dupErrnos (EMFILE)
      ck("dup at RLIMIT_NOFILE: EMFILE", v == -EMFILE, v);
      hit = 1;
      break;
    }
    fds[cnt++] = (int)v;
  }
  if (!hit) ck("dup at RLIMIT_NOFILE: EMFILE", 0, cnt);
  for (int i = 0; i < cnt; i++) close(fds[i]);
  close(src);
  return bad;
}

static void t_dup(void) {
  char p[256]; pjoin(p, sizeof(p), "reg");
  int f1 = open(p, O_RDONLY), f2 = open(p, O_RDONLY);
  ck("dup setup open", f1 >= 0 && f2 >= 0, f1 < 0 ? f1 : f2);
  if (f1 >= 0) close(f1);
  // Fd.lean: dupRow, dupInstall => LowestFreeFrom i.k 0 fd.toNat
  long v = sc6(NR_DUP, (ul)f2, 0, 0, 0, 0, 0);
  ck("dup returns lowest free fd", f1 >= 0 && v == f1, v);
  char b[4];
  long rr = sc6(NR_READ, (ul)v, (ul)b, 4, 0, 0, 0);
  ck("  duped fd is readable", rr == 4, rr);
  long rw = sc6(NR_WRITE, (ul)v, (ul)"x", 1, 0, 0, 0);
  ck("  duped O_RDONLY fd is not writable (EBADF)", rw == -EBADF, rw);
  off_t off = lseek(f2, 0, SEEK_CUR);
  ck("  duped fd shares file offset with original", off == 4, (long)off);
  if (v >= 0) close((int)v);

  // Fd.lean: fdArg reads low 32 bits
  v = sc6(NR_DUP, (ul)f2 | HI, 0, 0, 0, 0, 0);
  ck("dup(fd|HI) returns lowest free fd", f1 >= 0 && v == f1, v);
  if (v >= 0) close((int)v);
  if (f2 >= 0) close(f2);

  // Fd.lean: dupErrnos (EBADF)
  v = sc6(NR_DUP, (ul)closed_fd(), 0, 0, 0, 0, 0);
  ck("dup closed fd: EBADF", v == -EBADF, v);
  v = sc6(NR_DUP, ALL32, 0, 0, 0, 0, 0);
  ck("dup(-1): EBADF", v == -EBADF, v);

  child("dup EMFILE", child_dup_emfile);
}

// ---------- 5. fcntl (Fd.lean: fcntlRow) ----------
static int child_fcntl_emfile(void) {
  bad = 0;
  int src = open_src_fd();
  if (src < 0) { ck("fcntl EMFILE open", 0, -errno); return bad; }
  struct rlimit rl; if (getrlimit(RLIMIT_NOFILE, &rl) < 0) { ck("fcntl EMFILE getrlimit", 0, -errno); close(src); return bad; }
  rlim_t target = choose_nofile_target(&rl);
  if (target < 4) { skip("fcntl F_DUPFD EMFILE", "limit too small", (long)target); close(src); return 0; }
  struct rlimit nl = { target, rl.rlim_max };
  if (setrlimit(RLIMIT_NOFILE, &nl) < 0) { skip("fcntl F_DUPFD EMFILE", "setrlimit refused", -errno); close(src); return 0; }
  ul base = (ul)(target - 4);
  int fds[256], cnt = 0, hit = 0;
  while (cnt < 256) {
    long v = sc6(NR_FCNTL, (ul)src, F_DUPFD, base, 0, 0, 0);
    if (v < 0) {
      // Fd.lean: fcntlRow, ErrIn fcntlErrnos (EMFILE)
      ck("fcntl(F_DUPFD, base) when tail full: EMFILE", v == -EMFILE, v);
      hit = 1;
      break;
    }
    fds[cnt++] = (int)v;
  }
  if (!hit) ck("fcntl(F_DUPFD, base) when tail full: EMFILE", 0, cnt);
  for (int i = 0; i < cnt; i++) close(fds[i]);
  close(src);
  return bad;
}

static int child_fcntl_locks(void) {
  bad = 0;
  char lp[256]; pjoin(lp, sizeof(lp), "lock_file");
  int fd = open(lp, O_RDWR | O_CREAT | O_TRUNC, 0600);
  if (fd < 0) { ck("fcntl locks open", 0, -errno); return bad; }
  if (write(fd, "0123456789abcdef", 16) != 16) { ck("fcntl locks write", 0, -errno); close(fd); return bad; }

  // Parent holds write lock on byte 0; child tests EAGAIN, EINTR, EDEADLK
  struct flock fl = { .l_type = F_WRLCK, .l_whence = SEEK_SET, .l_start = 0, .l_len = 4 };
  if (fcntl(fd, F_SETLK, &fl) < 0) { skip("fcntl lock tests", "F_SETLK failed", -errno); close(fd); return 0; }

  int syncp[2], resp[2];
  if (pipe(syncp) < 0) { ck("fcntl locks sync pipe", 0, -errno); close(fd); return bad; }
  if (pipe(resp) < 0) { ck("fcntl locks res pipe", 0, -errno); close(syncp[0]); close(syncp[1]); close(fd); return bad; }
  fflush(stdout);
  pid_t c = fork();
  if (c < 0) {
    skip("fcntl lock child", "fork refused", -errno);
    close(syncp[0]); close(syncp[1]); close(resp[0]); close(resp[1]); close(fd); return 0;
  }
  if (!c) {
    bad = 0;
    close(syncp[0]);
    close(resp[0]);
    sigset_t a; sigemptyset(&a); sigaddset(&a, SIGALRM);
    sigprocmask(SIG_UNBLOCK, &a, NULL);
    alarm(4);
    int cfd = open(lp, O_RDWR);
    if (cfd < 0) { ck("fcntl lock child open", 0, -errno); close(syncp[1]); close(resp[1]); fflush(stdout); _exit(bad); }
    // Test EAGAIN on conflicting F_SETLK
    struct flock cf = { .l_type = F_WRLCK, .l_whence = SEEK_SET, .l_start = 0, .l_len = 4 };
    long v = sc6(NR_FCNTL, (ul)cfd, F_SETLK, (ul)&cf, 0, 0, 0);
    // Fd.lean: fcntlRow, ErrIn fcntlErrnos (EAGAIN)
    ck("fcntl(F_SETLK) conflicting lock: EAGAIN", v == -EAGAIN, v);

    // Test EINTR on blocking F_SETLKW
    int tr = arm_eintr_timer();
    if (tr < 0) {
      ck("fcntl(F_SETLKW) EINTR timer setup", 0, tr);
    } else {
      v = sc6(NR_FCNTL, (ul)cfd, F_SETLKW, (ul)&cf, 0, 0, 0);
      disarm_eintr_timer();
      // Fd.lean: fcntlRow, ErrIn fcntlErrnos (EINTR)
      ck("fcntl(F_SETLKW) interrupted: EINTR", v == -EINTR, v);
    }
    struct sigaction sa;
    memset(&sa, 0, sizeof(sa));
    sa.sa_handler = SIG_DFL;
    sigemptyset(&sa.sa_mask);
    sigaction(SIGALRM, &sa, NULL);
    alarm(2);

    // Test EDEADLK: child locks byte 8, signals parent, then blocks on byte 0
    struct flock cf2 = { .l_type = F_WRLCK, .l_whence = SEEK_SET, .l_start = 8, .l_len = 4 };
    if (fcntl(cfd, F_SETLK, &cf2) < 0) {
      ck("fcntl(F_SETLKW) deadlock child lock 8", 0, -errno);
    } else if (write(syncp[1], "1", 1) != 1) {
      ck("fcntl(F_SETLKW) deadlock sync write", 0, -errno);
    } else {
      usleep(40000);
      v = sc6(NR_FCNTL, (ul)cfd, F_SETLKW, (ul)&cf, 0, 0, 0);
      ck("fcntl(F_SETLKW) deadlock child side (EDEADLK or 0)", v == -EDEADLK || v == 0, v);
      if (write(resp[1], &v, sizeof(v)) != (ssize_t)sizeof(v))
        ck("fcntl(F_SETLKW) deadlock report child result", 0, -errno);
    }
    close(cfd);
    close(syncp[1]);
    close(resp[1]);
    fflush(stdout);
    _exit(bad > 125 ? 125 : bad);
  }
  close(syncp[1]);
  close(resp[1]);
  char ch = 0;
  long pv = -999;
  int ran_parent = 0;
  if (read(syncp[0], &ch, 1) == 1) {
    struct flock pf2 = { .l_type = F_WRLCK, .l_whence = SEEK_SET, .l_start = 8, .l_len = 4 };
    pv = sc6(NR_FCNTL, (ul)fd, F_SETLKW, (ul)&pf2, 0, 0, 0);
    ran_parent = 1;
    // Fd.lean: fcntlRow, ErrIn fcntlErrnos (EDEADLK or 0 if child got EDEADLK first)
    ck("fcntl(F_SETLKW) deadlock parent side (EDEADLK or 0)", pv == -EDEADLK || pv == 0, pv);
  } else {
    ck("fcntl(F_SETLKW) deadlock sync read", 0, -errno);
  }
  close(fd);
  long cv = -999;
  int have_cv = (read(resp[0], &cv, sizeof(cv)) == (ssize_t)sizeof(cv));
  if (ran_parent) {
    int pair_ok = have_cv && ((cv == -EDEADLK && pv == 0) || (cv == 0 && pv == -EDEADLK));
    ck("  fcntl(F_SETLKW) deadlock: one EDEADLK and one 0", pair_ok, have_cv ? cv : -999);
  }
  int st = 0;
  pid_t waited;
  do { waited = waitpid(c, &st, 0); } while (waited < 0 && errno == EINTR);
  if (waited < 0) ck("fcntl lock child waitpid", 0, -errno);
  else if (!WIFEXITED(st)) ck("fcntl lock child terminated", 0, WIFSIGNALED(st) ? -WTERMSIG(st) : st);
  else bad += WEXITSTATUS(st);
  close(syncp[0]);
  close(resp[0]);
  return bad;
}

static void t_fcntl(void) {
  char p[256]; pjoin(p, sizeof(p), "reg");
  int fd = open(p, O_RDWR);

  // Fd.lean: fcntlRow, F_DUPFD => LowestFreeFrom i.k (fdArg arg) fd.toNat
  int exp = lowest_free_fd(20);
  long v = sc6(NR_FCNTL, (ul)fd, F_DUPFD, 20, 0, 0, 0);
  ck("fcntl(F_DUPFD, 20) returns lowest free >= 20", v == exp, v);
  if (v >= 0) close((int)v);

  // Fd.lean: fcntlRow, F_DUPFD_CLOEXEC with upper 32 bits on fd and cmd
  v = sc6(NR_FCNTL, (ul)fd | HI, (ul)F_DUPFD_CLOEXEC | HI, 20, 0, 0, 0);
  ck("fcntl(fd|HI, F_DUPFD_CLOEXEC|HI, 20) returns lowest free >= 20", v == exp, v);
  if (v >= 0) close((int)v);

  // Fd.lean: fcntlRow, F_DUPFD with upper 32 bits on arg (rule uses fdArg (args 2) = 20)
  v = sc6(NR_FCNTL, (ul)fd, F_DUPFD, 20UL | HI, 0, 0, 0);
  ck("fcntl(F_DUPFD, 20|HI): == exp", exp >= 0 && v == exp, v);
  if (v >= 0) close((int)v);

  // F_DUPFD with arg = -1 (0xffffffff) -> EINVAL
  v = sc6(NR_FCNTL, (ul)fd, F_DUPFD, ALL32, 0, 0, 0);
  ck("fcntl(F_DUPFD, -1): EINVAL", v == -EINVAL, v);

  // F_DUPFD with arg >= RLIMIT_NOFILE -> EINVAL
  struct rlimit nofile;
  if (getrlimit(RLIMIT_NOFILE, &nofile) == 0 && nofile.rlim_cur <= INT_MAX) {
    v = sc6(NR_FCNTL, (ul)fd, F_DUPFD, (ul)nofile.rlim_cur, 0, 0, 0);
    ck("fcntl(F_DUPFD, soft limit of open files): EINVAL", v == -EINVAL, v);
  } else skip("fcntl(F_DUPFD, soft limit of open files)", "limit not readable or too large", 0);

  // F_DUPFD on closed fd -> EBADF
  v = sc6(NR_FCNTL, (ul)closed_fd(), F_DUPFD, 0, 0, 0, 0);
  ck("fcntl(closed, F_DUPFD, 0): EBADF", v == -EBADF, v);

  // Non-F_DUPFD commands: F_GETFD, F_SETFD, F_GETFL, F_SETFL with upper 32 bits
  v = sc6(NR_FCNTL, (ul)fd | HI, (ul)F_SETFD | HI, FD_CLOEXEC | HI, 0, 0, 0);
  ck("fcntl(fd|HI, F_SETFD|HI, FD_CLOEXEC|HI): 0", v == 0, v);
  v = sc6(NR_FCNTL, (ul)fd | HI, (ul)F_GETFD | HI, 0, 0, 0, 0);
  ck("fcntl(fd|HI, F_GETFD|HI): FD_CLOEXEC", v == FD_CLOEXEC, v);

  // Fd.lean: fcntlBuffers => writes confined to [arg, arg + 32)
  unsigned char gbuf[128];
  // F_GETLK
  gfill(gbuf, sizeof(gbuf));
  struct flock *flp = (struct flock *)(gbuf + 32);
  memset(flp, 0, sizeof(*flp));
  flp->l_type = F_WRLCK; flp->l_whence = SEEK_SET; flp->l_start = 0; flp->l_len = 4;
  v = sc6(NR_FCNTL, (ul)fd, F_GETLK, (ul)flp, 0, 0, 0);
  ck("fcntl(F_GETLK): 0", v == 0, v);
  ck("  guard bytes around [arg, arg+32) untouched", gok(gbuf, 32, 32, sizeof(gbuf) - 64), 0);

  // F_OFD_GETLK
  gfill(gbuf, sizeof(gbuf));
  memset(flp, 0, sizeof(*flp));
  flp->l_type = F_WRLCK; flp->l_whence = SEEK_SET; flp->l_start = 0; flp->l_len = 4;
  v = sc6(NR_FCNTL, (ul)fd, F_OFD_GETLK, (ul)flp, 0, 0, 0);
  ck("fcntl(F_OFD_GETLK): 0", v == 0, v);
  ck("  guard bytes around [arg, arg+32) untouched", gok(gbuf, 32, 32, sizeof(gbuf) - 64), 0);

  // F_GETOWN_EX
  gfill(gbuf, sizeof(gbuf));
  v = sc6(NR_FCNTL, (ul)fd, F_GETOWN_EX, (ul)(gbuf + 32), 0, 0, 0);
  ck("fcntl(F_GETOWN_EX): 0", v == 0, v);
  ck("  guard bytes around [arg, arg+32) untouched", gok(gbuf, 32, 32, sizeof(gbuf) - 64), 0);

  // F_GETOWNER_UIDS
  gfill(gbuf, sizeof(gbuf));
  v = sc6(NR_FCNTL, (ul)fd, F_GETOWNER_UIDS, (ul)(gbuf + 32), 0, 0, 0);
  ck("fcntl(F_GETOWNER_UIDS): 0", v == 0, v);
  ck("  guard bytes around [arg, arg+32) untouched", gok(gbuf, 32, 32, sizeof(gbuf) - 64), 0);

  // F_GET_RW_HINT / F_GET_FILE_RW_HINT on reg file
  gfill(gbuf, sizeof(gbuf));
  v = sc6(NR_FCNTL, (ul)fd, F_GET_RW_HINT, (ul)(gbuf + 32), 0, 0, 0);
  ck("fcntl(reg, F_GET_RW_HINT): 0", v == 0, v);
  ck("  guard bytes around [arg, arg+32) untouched", gok(gbuf, 32, 32, sizeof(gbuf) - 64), 0);

  gfill(gbuf, sizeof(gbuf));
  v = sc6(NR_FCNTL, (ul)fd, F_GET_FILE_RW_HINT, (ul)(gbuf + 32), 0, 0, 0);
  ck("fcntl(reg, F_GET_FILE_RW_HINT): EINVAL", v == -EINVAL, v);
  ck("  guard bytes around [arg, arg+32) untouched", gok(gbuf, 32, 32, sizeof(gbuf) - 64), 0);

  // Edge-case errno probes against fcntlErrnos!
  v = sc6(NR_FCNTL, (ul)fd, 9999, 0, 0, 0, 0);
  ck("fcntl unknown cmd 9999: EINVAL", v == -EINVAL, v);

  v = sc6(NR_FCNTL, (ul)fd, F_GETLK, 8, 0, 0, 0);
  ck("fcntl(F_GETLK, bad addr): EFAULT", v == -EFAULT, v);

  v = sc6(NR_FCNTL, (ul)fd, F_NOTIFY, DN_ACCESS, 0, 0, 0);
  ck("fcntl(reg, F_NOTIFY): ENOTDIR", v == -ENOTDIR, v);

  v = sc6(NR_FCNTL, (ul)fd, F_GETPIPE_SZ, 0, 0, 0, 0);
  ck("fcntl(reg, F_GETPIPE_SZ): EBADF", v == -EBADF, v);

  v = sc6(NR_FCNTL, (ul)fd, F_GET_SEALS, 0, 0, 0, 0);
  ck("fcntl(reg, F_GET_SEALS): EINVAL", v == -EINVAL, v);

  // F_SETLK F_WRLCK on O_RDONLY fd -> EBADF
  int rofd = open(p, O_RDONLY);
  ck("fcntl O_RDONLY setup open", rofd >= 0, rofd);
  struct flock flw = { .l_type = F_WRLCK, .l_whence = SEEK_SET, .l_start = 0, .l_len = 1 };
  v = sc6(NR_FCNTL, (ul)rofd, F_SETLK, (ul)&flw, 0, 0, 0);
  ck("fcntl(O_RDONLY, F_SETLK, F_WRLCK): EBADF", v == -EBADF, v);

  // F_SETLEASE when file opened twice -> EAGAIN
  v = sc6(NR_FCNTL, (ul)fd, F_SETLEASE, F_WRLCK, 0, 0, 0);
  ck("fcntl(F_SETLEASE, F_WRLCK) with 2nd open fd: EAGAIN", v == -EAGAIN, v);
  if (rofd >= 0) close(rofd);

  // Pipe fcntl tests: F_SETPIPE_SZ EBUSY / EPERM, F_GETLK on pipe, F_GET_RW_HINT on pipe
  int pp[2];
  if (pipe(pp) == 0) {
    long ps = sysconf(_SC_PAGESIZE);
    if (ps > 0 && ps <= 65536) {
      size_t want = (size_t)ps * 2;
      char *chunk = malloc(want);
      if (!chunk) {
        ck("fcntl pipe shrink malloc", 0, -ENOMEM);
      } else {
        memset(chunk, 'x', want);
        fcntl(pp[1], F_SETFL, O_NONBLOCK);
        if (write(pp[1], chunk, want) == (ssize_t)want) {
          v = sc6(NR_FCNTL, (ul)pp[0], F_SETPIPE_SZ, (ul)ps, 0, 0, 0);
          ck("fcntl(pipe, F_SETPIPE_SZ < buffered): EBUSY", v == -EBUSY, v);
        } else skip("fcntl pipe shrink EBUSY", "pipe holds fewer than 2 pages", 0);
        free(chunk);
      }
    } else skip("fcntl pipe shrink EBUSY", "unexpected page size", ps);
    // Bounded request, even if permitted. No large pipe allocation.
    v = sc6(NR_FCNTL, (ul)pp[0], F_SETPIPE_SZ, 2UL << 20, 0, 0, 0);
    ck("fcntl(pipe, F_SETPIPE_SZ 2 MiB): EPERM", v == -EPERM, v);

    gfill(gbuf, sizeof(gbuf));
    memset(flp, 0, sizeof(*flp));
    flp->l_type = F_WRLCK; flp->l_whence = SEEK_SET; flp->l_start = 0; flp->l_len = 4;
    v = sc6(NR_FCNTL, (ul)pp[0], F_GETLK, (ul)flp, 0, 0, 0);
    ck("fcntl(pipe, F_GETLK valid flock): 0 and F_UNLCK", v == 0 && flp->l_type == F_UNLCK, v);
    ck("  guard bytes around [arg, arg+32) untouched", gok(gbuf, 32, 32, sizeof(gbuf) - 64), 0);

    gfill(gbuf, sizeof(gbuf));
    v = sc6(NR_FCNTL, (ul)pp[0], F_GETLK, (ul)flp, 0, 0, 0);
    ck("fcntl(pipe, F_GETLK invalid flock): EINVAL", v == -EINVAL, v);
    ck("  guard bytes around [arg, arg+32) untouched", gok(gbuf, 32, 32, sizeof(gbuf) - 64), 0);

    gfill(gbuf, sizeof(gbuf));
    v = sc6(NR_FCNTL, (ul)pp[0], F_GET_RW_HINT, (ul)(gbuf + 32), 0, 0, 0);
    ck("fcntl(pipe, F_GET_RW_HINT): 0", v == 0, v);
    ck("  guard bytes around [arg, arg+32) untouched", gok(gbuf, 32, 32, sizeof(gbuf) - 64), 0);

    v = sc6(NR_FCNTL, (ul)pp[0], F_SETLEASE, F_WRLCK, 0, 0, 0);
    ck("fcntl(pipe, F_SETLEASE): EINVAL", v == -EINVAL, v);
    close(pp[0]); close(pp[1]);
  }

  // O_PATH fd fcntl
  int pfd = open(p, O_PATH);
  ck("fcntl O_PATH setup open", pfd >= 0, pfd);
  v = sc6(NR_FCNTL, (ul)pfd, F_GETFL, 0, 0, 0, 0);
  ck("fcntl(O_PATH, F_GETFL): O_PATH", v == O_PATH, v);
  v = sc6(NR_FCNTL, (ul)pfd, F_SETFL, O_NONBLOCK, 0, 0, 0);
  ck("fcntl(O_PATH, F_SETFL): EBADF", v == -EBADF, v);
  close(pfd);

  close(fd);
  child("fcntl F_DUPFD EMFILE", child_fcntl_emfile);
  child("fcntl locks", child_fcntl_locks);
}

// ---------- 6. lseek (Fd.lean: lseekRow) ----------
static void t_lseek(void) {
  char p[256]; pjoin(p, sizeof(p), "reg");
  int fd = open(p, O_RDONLY);

  // Fd.lean: lseekRow, keepRow, any ok value
  long v = sc6(NR_LSEEK, (ul)fd, 3, SEEK_SET, 0, 0, 0);
  ck("lseek(SEEK_SET, 3): 3", v == 3, v);
  v = sc6(NR_LSEEK, (ul)fd | HI, 2, (ul)SEEK_CUR | HI, 0, 0, 0);
  ck("lseek(fd|HI, 2, SEEK_CUR|HI): 5", v == 5, v);
  v = sc6(NR_LSEEK, (ul)fd, 0, SEEK_END, 0, 0, 0);
  ck("lseek(SEEK_END, 0): 22", v == 22, v);
  long big = 0x100000005L;
  v = sc6(NR_LSEEK, (ul)fd, (ul)big, SEEK_SET, 0, 0, 0);
  ck("lseek(SEEK_SET, 64-bit offset): full X0", v == big, v);

  // Errors in lseekRow: EBADF, EINVAL, ENOMEM, ENXIO, EOVERFLOW, EPERM, ESPIPE, ESRCH
  v = sc6(NR_LSEEK, (ul)fd, LLONG_MAX, SEEK_CUR, 0, 0, 0);
  // lseekRow permits any successful value and the listed errors, including EINVAL.
  ck("lseek overflow: EINVAL", v == -EINVAL, v);

  v = sc6(NR_LSEEK, (ul)fd, (ul)-1L, SEEK_SET, 0, 0, 0);
  ck("lseek negative offset: EINVAL", v == -EINVAL, v);

  v = sc6(NR_LSEEK, (ul)fd, 0, 99, 0, 0, 0);
  ck("lseek bad whence: EINVAL", v == -EINVAL, v);

  v = sc6(NR_LSEEK, (ul)fd, 1000, SEEK_DATA, 0, 0, 0);
  ck("lseek SEEK_DATA past EOF: ENXIO", v == -ENXIO, v);
  close(fd);

  v = sc6(NR_LSEEK, (ul)closed_fd(), 0, SEEK_SET, 0, 0, 0);
  ck("lseek closed fd: EBADF", v == -EBADF, v);

  int pfd = open(p, O_PATH);
  v = sc6(NR_LSEEK, (ul)pfd, 0, SEEK_SET, 0, 0, 0);
  ck("lseek O_PATH fd: EBADF", v == -EBADF, v);
  close(pfd);

  int pp[2];
  if (pipe(pp) == 0) {
    v = sc6(NR_LSEEK, (ul)pp[0], 0, SEEK_CUR, 0, 0, 0);
    ck("lseek on pipe: ESPIPE", v == -ESPIPE, v);
    close(pp[0]); close(pp[1]);
  }
}

// ---------- 7. fstat (Fstat.lean: fstatRow) ----------
static void t_fstat(void) {
  char p[256]; pjoin(p, sizeof(p), "reg");
  int fd = open(p, O_RDONLY);
  unsigned char buf[256];

  // Fstat.lean: fstatRow, statSize = 128, v = 0, writes = [⟨args 1, 128⟩]
  gfill(buf, sizeof(buf));
  long v = sc6(NR_FSTAT, (ul)fd, (ul)(buf + 64), 0, 0, 0, 0);
  ck("fstat(reg): 0", v == 0, v);
  ck("  guard bytes around [buf, buf+128) untouched", gok(buf, 64, 128, sizeof(buf) - 192), 0);

  // Fstat.lean: fdArg reads low 32 bits
  gfill(buf, sizeof(buf));
  v = sc6(NR_FSTAT, (ul)fd | HI, (ul)(buf + 64), 0, 0, 0, 0);
  ck("fstat(fd|HI): 0", v == 0, v);
  ck("  guard bytes around [buf, buf+128) untouched", gok(buf, 64, 128, sizeof(buf) - 192), 0);

  v = sc6(NR_FSTAT, (ul)fd, 8, 0, 0, 0, 0);
  ck("fstat bad statbuf: EFAULT", v == -EFAULT, v);
  close(fd);

  int pfd = open(p, O_PATH);
  gfill(buf, sizeof(buf));
  v = sc6(NR_FSTAT, (ul)pfd, (ul)(buf + 64), 0, 0, 0, 0);
  ck("fstat(O_PATH fd): 0", v == 0, v);
  ck("  guard bytes around [buf, buf+128) untouched", gok(buf, 64, 128, sizeof(buf) - 192), 0);
  close(pfd);

  // Fstat.lean: ok requires (i.k.fds fd).isSome = true
  v = sc6(NR_FSTAT, (ul)closed_fd(), (ul)(buf + 64), 0, 0, 0, 0);
  ck("fstat closed fd: EBADF", v == -EBADF, v);
}

// ---------- 8. newfstatat (Fstat.lean: newfstatatRow) ----------
static void t_newfstatat(void) {
  int dfd = open(tmpdir, O_RDONLY | O_DIRECTORY);
  unsigned char buf[256];
  char longp[4200]; memset(longp, 'a', 4150); longp[4150] = 0;

  // Fstat.lean: newfstatatRow, statSize = 128, v = 0
  gfill(buf, sizeof(buf));
  long v = sc6(NR_NEWFSTATAT, (ul)(ui)dfd, (ul)"reg", (ul)(buf + 64), 0, 0, 0);
  ck("newfstatat(dfd, reg): 0", v == 0, v);
  ck("  guard bytes around [buf, buf+128) untouched", gok(buf, 64, 128, sizeof(buf) - 192), 0);

  // Upper 32 bits set on dirfd and flags
  gfill(buf, sizeof(buf));
  v = sc6(NR_NEWFSTATAT, (ul)(ui)dfd | HI, (ul)"sym", (ul)(buf + 64), (ul)AT_SYMLINK_NOFOLLOW | HI, 0, 0);
  ck("newfstatat(dfd|HI, sym, NOFOLLOW|HI): 0", v == 0, v);
  ck("  guard bytes around [buf, buf+128) untouched", gok(buf, 64, 128, sizeof(buf) - 192), 0);

  // AT_EMPTY_PATH
  gfill(buf, sizeof(buf));
  v = sc6(NR_NEWFSTATAT, (ul)(ui)dfd, (ul)"", (ul)(buf + 64), AT_EMPTY_PATH, 0, 0);
  ck("newfstatat(dfd, \"\", AT_EMPTY_PATH): 0", v == 0, v);
  ck("  guard bytes around [buf, buf+128) untouched", gok(buf, 64, 128, sizeof(buf) - 192), 0);

  // Errors in newfstatatErrnos: ENOENT, EBADF, ENOMEM, EACCES, EFAULT, ENOTDIR, EINVAL, ENAMETOOLONG, ELOOP, EOVERFLOW, EIO, EPERM, ESRCH
  v = sc6(NR_NEWFSTATAT, (ul)(ui)dfd, (ul)"missing", (ul)(buf + 64), 0, 0, 0);
  ck("newfstatat missing: ENOENT", v == -ENOENT, v);

  v = sc6(NR_NEWFSTATAT, (ul)closed_fd(), (ul)"reg", (ul)(buf + 64), 0, 0, 0);
  ck("newfstatat bad dirfd: EBADF", v == -EBADF, v);

  v = sc6(NR_NEWFSTATAT, (ul)(ui)dfd, (ul)"noaccess_dir/inside", (ul)(buf + 64), 0, 0, 0);
  ck("newfstatat dir mode 0000: EACCES", v == -EACCES, v);

  v = sc6(NR_NEWFSTATAT, (ul)(ui)dfd, 8, (ul)(buf + 64), 0, 0, 0);
  ck("newfstatat bad path: EFAULT", v == -EFAULT, v);

  v = sc6(NR_NEWFSTATAT, (ul)(ui)dfd, (ul)"reg", 8, 0, 0, 0);
  ck("newfstatat bad statbuf: EFAULT", v == -EFAULT, v);

  v = sc6(NR_NEWFSTATAT, (ul)(ui)dfd, (ul)"reg/x", (ul)(buf + 64), 0, 0, 0);
  ck("newfstatat file as dir: ENOTDIR", v == -ENOTDIR, v);

  v = sc6(NR_NEWFSTATAT, (ul)(ui)dfd, (ul)"reg", (ul)(buf + 64), 0x123456, 0, 0);
  ck("newfstatat bad flags: EINVAL", v == -EINVAL, v);

  v = sc6(NR_NEWFSTATAT, (ul)(ui)dfd, (ul)longp, (ul)(buf + 64), 0, 0, 0);
  ck("newfstatat long path: ENAMETOOLONG", v == -ENAMETOOLONG, v);

  v = sc6(NR_NEWFSTATAT, (ul)(ui)dfd, (ul)"loopA", (ul)(buf + 64), 0, 0, 0);
  ck("newfstatat symlink loop: ELOOP", v == -ELOOP, v);

  close(dfd);
}

// ---------- 9. pipe2 (Fd.lean: pipe2Row) ----------
static int child_pipe2_emfile(void) {
  bad = 0;
  int src = open_src_fd();
  if (src < 0) { ck("pipe2 EMFILE open", 0, -errno); return bad; }
  struct rlimit rl; if (getrlimit(RLIMIT_NOFILE, &rl) < 0) { ck("pipe2 EMFILE getrlimit", 0, -errno); close(src); return bad; }
  rlim_t target = choose_nofile_target(&rl);
  struct rlimit nl = { target, rl.rlim_max };
  if (setrlimit(RLIMIT_NOFILE, &nl) < 0) { skip("pipe2 EMFILE", "setrlimit refused", -errno); close(src); return 0; }
  int fds[256], cnt = 0, full = 0;
  while (cnt < 256) {
    int f = dup(src);
    if (f < 0) { full = (errno == EMFILE); break; }
    fds[cnt++] = f;
  }
  if (!full || cnt <= 0) {
    ck("pipe2 EMFILE fill setup", 0, cnt);
  } else {
    int p[2] = {-1, -1};
    // Fd.lean: pipe2Row, 0 free => EMFILE
    long v = sc6(NR_PIPE2, (ul)p, 0, 0, 0, 0, 0);
    ck("pipe2 with 0 free fds: EMFILE", v == -EMFILE, v);
    // Close 1 fd so 1 free (< 2 needed) => EMFILE and no fd leaked!
    int freed = fds[--cnt]; close(freed);
    v = sc6(NR_PIPE2, (ul)p, 0, 0, 0, 0, 0);
    ck("pipe2 with 1 free fd: EMFILE", v == -EMFILE, v);
    // Fd.lean: pipe2Row, err => e.k' = i.k (freed fd still free!)
    int is_free = (fcntl(freed, F_GETFD) < 0 && errno == EBADF);
    ck("  no fd leaked on EMFILE", is_free, is_free ? EBADF : 0);
  }
  for (int i = 0; i < cnt; i++) close(fds[i]);
  close(src);
  return bad;
}

static void t_pipe2(void) {
  char p[256]; pjoin(p, sizeof(p), "reg");
  int f1 = open(p, O_RDONLY), f2 = open(p, O_RDONLY), f3 = open(p, O_RDONLY);
  ck("pipe2 gap setup", f1 >= 0 && f2 >= 0 && f3 >= 0, f1 < 0 ? f1 : (f2 < 0 ? f2 : f3));
  if (f1 >= 0) close(f1);
  if (f3 >= 0) close(f3);
  int exp0 = f1, exp1 = f1 >= 0 ? lowest_free_fd(f1 + 1) : -1;
  unsigned char buf[128]; gfill(buf, sizeof(buf));
  int *pp = (int *)(buf + 32);
  // Fd.lean: pipe2Row, LowestFreeFrom twice, writes = [⟨args 0, 8⟩]
  long v = sc6(NR_PIPE2, (ul)pp, (ul)(O_CLOEXEC | O_NONBLOCK) | HI, 0, 0, 0, 0);
  ck("pipe2(O_CLOEXEC|O_NONBLOCK|HI): 0", v == 0, v);
  int fds_ok = (v == 0 && exp0 >= 0 && exp1 > exp0 && pp[0] == exp0 && pp[1] == exp1);
  ck("  rd and wr are two lowest free fds", fds_ok, fds_ok ? (long)pp[0] * 1000L + pp[1] : (long)pp[0]);
  ck("  guard bytes around [fds, fds+8) untouched", gok(buf, 32, 8, sizeof(buf) - 40), 0);
  if (v == 0) {
    // Fd.lean: rd is (true, false), wr is (false, true)
    long rw = sc6(NR_WRITE, (ul)pp[0], (ul)"a", 1, 0, 0, 0);
    ck("  pipe rd not writable (EBADF)", rw == -EBADF, rw);
    long rr = sc6(NR_READ, (ul)pp[1], (ul)buf, 1, 0, 0, 0);
    ck("  pipe wr not readable (EBADF)", rr == -EBADF, rr);
    char ch = 0;
    long pw = sc6(NR_WRITE, (ul)pp[1], (ul)"z", 1, 0, 0, 0);
    long pr = sc6(NR_READ, (ul)pp[0], (ul)&ch, 1, 0, 0, 0);
    ck("  pipe wr writable and rd readable", pw == 1 && pr == 1 && ch == 'z', pr);
    close(pp[0]); close(pp[1]);
  }
  if (f2 >= 0) close(f2);

  // Errors: EINVAL, EFAULT (no fd leaked!)
  v = sc6(NR_PIPE2, (ul)pp, 1, 0, 0, 0, 0);
  ck("pipe2 invalid flags 1: EINVAL", v == -EINVAL, v);

  // Probe O_EXCL (O_NOTIFICATION_PIPE): measured 0 on this kernel config
  v = sc6(NR_PIPE2, (ul)pp, O_EXCL, 0, 0, 0, 0);
  ck("pipe2(O_EXCL): 0", v == 0, v);
  if (v == 0) { close(pp[0]); close(pp[1]); }

  int before0 = lowest_free_fd(0);
  int before1 = before0 >= 0 ? lowest_free_fd(before0 + 1) : -1;
  v = sc6(NR_PIPE2, 8, 0, 0, 0, 0, 0);
  ck("pipe2 bad fds addr: EFAULT", v == -EFAULT, v);
  // Fd.lean: pipe2Row, err => e.k' = i.k (neither fd installed!)
  int after0 = lowest_free_fd(0);
  int after1 = after0 >= 0 ? lowest_free_fd(after0 + 1) : -1;
  ck("  no fd leaked after pipe2 EFAULT (first two slots)",
     before0 >= 0 && before1 > before0 && after0 == before0 && after1 == before1,
     after0 == before0 ? after1 : after0);

  child("pipe2 EMFILE", child_pipe2_emfile);
}

// ---------- 10. eventfd2 (Fd.lean: eventfd2Row) ----------
static int child_eventfd2_emfile(void) {
  bad = 0;
  int src = open_src_fd();
  if (src < 0) { ck("eventfd2 EMFILE open", 0, -errno); return bad; }
  struct rlimit rl; if (getrlimit(RLIMIT_NOFILE, &rl) < 0) { ck("eventfd2 EMFILE getrlimit", 0, -errno); close(src); return bad; }
  rlim_t target = choose_nofile_target(&rl);
  struct rlimit nl = { target, rl.rlim_max };
  if (setrlimit(RLIMIT_NOFILE, &nl) < 0) { skip("eventfd2 EMFILE", "setrlimit refused", -errno); close(src); return 0; }
  int fds[256], cnt = 0, full = 0;
  while (cnt < 256) { int f = dup(src); if (f < 0) { full = (errno == EMFILE); break; } fds[cnt++] = f; }
  if (!full) {
    ck("eventfd2 EMFILE fill setup", 0, cnt);
  } else {
    // Fd.lean: eventfd2Row, ErrIn eventfd2Errnos (EMFILE)
    long v = sc6(NR_EVENTFD2, 0, 0, 0, 0, 0, 0);
    ck("eventfd2 at RLIMIT_NOFILE: EMFILE", v == -EMFILE, v);
  }
  for (int i = 0; i < cnt; i++) close(fds[i]);
  close(src);
  return bad;
}

static void t_eventfd2(void) {
  int src = open_src_fd();
  int f1 = src >= 0 ? dup(src) : -1;
  int f2 = src >= 0 ? dup(src) : -1;
  ck("eventfd2 gap setup", src >= 0 && f1 >= 0 && f2 >= 0, f1 < 0 ? f1 : f2);
  if (f1 >= 0) close(f1);
  // Fd.lean: eventfd2Row, anonInstall (lowest free fd, readable & writable), upper 32 bits ignored
  long v = sc6(NR_EVENTFD2, 5UL | HI, (ul)(EFD_NONBLOCK | EFD_CLOEXEC) | HI, 0, 0, 0, 0);
  ck("eventfd2(5|HI, EFD_NONBLOCK|EFD_CLOEXEC|HI): lowest free fd", f1 >= 0 && v == f1, v);
  if (v >= 0) {
    uint64_t val = 0, add = 3;
    long r = sc6(NR_READ, (ul)v, (ul)&val, 8, 0, 0, 0);
    ck("  eventfd2 readable and initval truncated to 32 bits (=5)", r == 8 && val == 5, (long)val);
    long w = sc6(NR_WRITE, (ul)v, (ul)&add, 8, 0, 0, 0);
    ck("  eventfd2 writable", w == 8, w);
    close((int)v);
  }
  if (f2 >= 0) close(f2);
  if (src >= 0) close(src);

  // Fd.lean: eventfd2Errnos (EINVAL)
  v = sc6(NR_EVENTFD2, 0, 0x123456, 0, 0, 0, 0);
  ck("eventfd2 bad flags: EINVAL", v == -EINVAL, v);

  child("eventfd2 EMFILE", child_eventfd2_emfile);
}

// ---------- 11. epoll_create1 (Fd.lean: epollCreate1Row) ----------
static int child_epoll_emfile(void) {
  bad = 0;
  int src = open_src_fd();
  if (src < 0) { ck("epoll_create1 EMFILE open", 0, -errno); return bad; }
  struct rlimit rl; if (getrlimit(RLIMIT_NOFILE, &rl) < 0) { ck("epoll_create1 EMFILE getrlimit", 0, -errno); close(src); return bad; }
  rlim_t target = choose_nofile_target(&rl);
  struct rlimit nl = { target, rl.rlim_max };
  if (setrlimit(RLIMIT_NOFILE, &nl) < 0) { skip("epoll_create1 EMFILE", "setrlimit refused", -errno); close(src); return 0; }
  int fds[256], cnt = 0, full = 0;
  while (cnt < 256) { int f = dup(src); if (f < 0) { full = (errno == EMFILE); break; } fds[cnt++] = f; }
  if (!full) {
    ck("epoll_create1 EMFILE fill setup", 0, cnt);
  } else {
    // Fd.lean: epollCreate1Row, ErrIn epollCreate1Errnos (EMFILE)
    long v = sc6(NR_EPOLL_CREATE1, 0, 0, 0, 0, 0, 0);
    ck("epoll_create1 at RLIMIT_NOFILE: EMFILE", v == -EMFILE, v);
  }
  for (int i = 0; i < cnt; i++) close(fds[i]);
  close(src);
  return bad;
}

static void t_epoll_create1(void) {
  int src = open_src_fd();
  int f1 = src >= 0 ? dup(src) : -1;
  int f2 = src >= 0 ? dup(src) : -1;
  ck("epoll_create1 gap setup", src >= 0 && f1 >= 0 && f2 >= 0, f1 < 0 ? f1 : f2);
  if (f1 >= 0) close(f1);
  // Fd.lean: epollCreate1Row, anonInstall (lowest free fd)
  long v = sc6(NR_EPOLL_CREATE1, (ul)EPOLL_CLOEXEC | HI, 0, 0, 0, 0, 0);
  ck("epoll_create1(EPOLL_CLOEXEC|HI): lowest free fd", f1 >= 0 && v == f1, v);
  if (v >= 0) close((int)v);
  if (f2 >= 0) close(f2);
  if (src >= 0) close(src);

  // Fd.lean: epollCreate1Errnos (EINVAL)
  v = sc6(NR_EPOLL_CREATE1, 1, 0, 0, 0, 0, 0);
  ck("epoll_create1 bad flags: EINVAL", v == -EINVAL, v);

  child("epoll_create1 EMFILE", child_epoll_emfile);
}

// ---------- 12. epoll_ctl (Fd.lean: epollCtlRow) ----------
static void t_epoll_ctl(void) {
  int ep = epoll_create1(EPOLL_CLOEXEC);
  int pp[2]; if (pipe(pp) < 0) _exit(2);
  struct epoll_event ev = { .events = EPOLLIN, .data.u64 = 0x1122334455667788ULL };
  struct epoll_event ev_copy = ev;

  // Fd.lean: epollCtlRow, keepRow (writes=[]), ok => v=0
  long v = sc6(NR_EPOLL_CTL, (ul)ep | HI, (ul)EPOLL_CTL_ADD | HI, (ul)pp[0] | HI, (ul)&ev, 0, 0);
  ck("epoll_ctl(ep|HI, ADD|HI, fd|HI): 0", v == 0, v);
  ck("  event struct untouched (writes=[])", memcmp(&ev, &ev_copy, sizeof(ev)) == 0, 0);

  // EEXIST
  v = sc6(NR_EPOLL_CTL, (ul)ep, EPOLL_CTL_ADD, (ul)pp[0], (ul)&ev, 0, 0);
  ck("epoll_ctl duplicate ADD: EEXIST", v == -EEXIST, v);

  // MOD
  ev.events = EPOLLIN | EPOLLET;
  v = sc6(NR_EPOLL_CTL, (ul)ep, EPOLL_CTL_MOD, (ul)pp[0], (ul)&ev, 0, 0);
  ck("epoll_ctl MOD: 0", v == 0, v);

  // DEL with NULL event
  v = sc6(NR_EPOLL_CTL, (ul)ep, EPOLL_CTL_DEL, (ul)pp[0], 0, 0, 0);
  ck("epoll_ctl DEL(NULL): 0", v == 0, v);

  // ENOENT
  v = sc6(NR_EPOLL_CTL, (ul)ep, EPOLL_CTL_DEL, (ul)pp[0], 0, 0, 0);
  ck("epoll_ctl DEL unregistered: ENOENT", v == -ENOENT, v);

  // EBADF
  int cfd = closed_fd();
  v = sc6(NR_EPOLL_CTL, (ul)cfd, EPOLL_CTL_ADD, (ul)pp[0], (ul)&ev, 0, 0);
  ck("epoll_ctl bad epfd: EBADF", v == -EBADF, v);
  v = sc6(NR_EPOLL_CTL, (ul)ep, EPOLL_CTL_ADD, (ul)cfd, (ul)&ev, 0, 0);
  ck("epoll_ctl bad fd: EBADF", v == -EBADF, v);

  // EINVAL (non-epoll epfd, ep==fd, bad op)
  v = sc6(NR_EPOLL_CTL, (ul)pp[0], EPOLL_CTL_ADD, (ul)pp[1], (ul)&ev, 0, 0);
  ck("epoll_ctl non-epoll epfd: EINVAL", v == -EINVAL, v);
  v = sc6(NR_EPOLL_CTL, (ul)ep, EPOLL_CTL_ADD, (ul)ep, (ul)&ev, 0, 0);
  ck("epoll_ctl ep==fd: EINVAL", v == -EINVAL, v);
  v = sc6(NR_EPOLL_CTL, (ul)ep, 99, (ul)pp[0], (ul)&ev, 0, 0);
  ck("epoll_ctl bad op: EINVAL", v == -EINVAL, v);

  // EFAULT
  v = sc6(NR_EPOLL_CTL, (ul)ep, EPOLL_CTL_ADD, (ul)pp[0], 8, 0, 0);
  ck("epoll_ctl bad event addr: EFAULT", v == -EFAULT, v);

  // EPERM (regular file)
  char p[256]; pjoin(p, sizeof(p), "reg");
  int rfd = open(p, O_RDONLY);
  v = sc6(NR_EPOLL_CTL, (ul)ep, EPOLL_CTL_ADD, (ul)rfd, (ul)&ev, 0, 0);
  ck("epoll_ctl regular file: EPERM", v == -EPERM, v);
  close(rfd);

  // ELOOP (circular epoll)
  int ep2 = epoll_create1(EPOLL_CLOEXEC);
  v = sc6(NR_EPOLL_CTL, (ul)ep, EPOLL_CTL_ADD, (ul)ep2, (ul)&ev, 0, 0);
  ck("epoll_ctl add ep2 to ep1: 0", v == 0, v);
  v = sc6(NR_EPOLL_CTL, (ul)ep2, EPOLL_CTL_ADD, (ul)ep, (ul)&ev, 0, 0);
  ck("epoll_ctl circular add ep1 to ep2: ELOOP", v == -ELOOP, v);
  close(ep2); close(ep); close(pp[0]); close(pp[1]);
}

// ---------- 13. epoll_pwait without mask (Fd.lean: epollPwaitRow) ----------
static int child_epoll_pwait_eintr(void) {
  bad = 0;
  int ep = epoll_create1(EPOLL_CLOEXEC);
  if (ep < 0) { ck("epoll_pwait EINTR epoll_create1", 0, -errno); return bad; }
  int tr = arm_eintr_timer();
  if (tr < 0) { ck("epoll_pwait EINTR timer setup", 0, tr); close(ep); return bad; }
  struct epoll_event evs[2];
  // Fd.lean: epollPwaitRow, err => EINTR
  long v = sc6(NR_EPOLL_PWAIT, (ul)ep, (ul)evs, 2, 1000, 0, 8);
  disarm_eintr_timer();
  ck("epoll_pwait blocking interrupted: EINTR", v == -EINTR, v);
  close(ep);
  return bad;
}

static void t_epoll_pwait(void) {
  int ep = epoll_create1(EPOLL_CLOEXEC);
  int p1[2], p2[2];
  if (ep < 0 || pipe(p1) < 0 || pipe(p2) < 0) _exit(2);
  struct epoll_event ev = { .events = EPOLLIN, .data.u64 = 1 };
  int a1 = epoll_ctl(ep, EPOLL_CTL_ADD, p1[0], &ev);
  ev.data.u64 = 2;
  int a2 = epoll_ctl(ep, EPOLL_CTL_ADD, p2[0], &ev);
  ck("epoll_pwait setup epoll_ctl", a1 == 0 && a2 == 0, a1 ? a1 : a2);

  unsigned char buf[160];
  // Nothing ready, timeout = 0 -> 0
  gfill(buf, sizeof(buf));
  // Fd.lean: epollPwaitRow, sigmask=0, n <= maxevents
  long v = sc6(NR_EPOLL_PWAIT, (ul)ep, (ul)(buf + 32), 2, 0, 0, 8);
  ck("epoll_pwait nothing ready, timeout=0: 0", v == 0, v);
  ck("  guard bytes around [events, events+32) untouched", gok(buf, 32, 32, sizeof(buf) - 64), 0);

  // 1 ready, upper 32 bits set on epfd, maxevents, timeout
  if (write(p1[1], "a", 1) != 1) _exit(2);
  gfill(buf, sizeof(buf));
  v = sc6(NR_EPOLL_PWAIT, (ul)ep | HI, (ul)(buf + 32), 2UL | HI, 0UL | HI, 0, 8);
  ck("epoll_pwait(ep|HI, max=2|HI, to=0|HI) 1 ready: 1", v == 1, v);
  ck("  guard bytes around [events, events+32) untouched", gok(buf, 32, 32, sizeof(buf) - 64), 0);

  // 2 ready, maxevents = 1 -> returns 1, guard bytes after 16 bytes untouched!
  if (write(p2[1], "b", 1) != 1) _exit(2);
  gfill(buf, sizeof(buf));
  v = sc6(NR_EPOLL_PWAIT, (ul)ep, (ul)(buf + 32), 1, 0, 0, 8);
  ck("epoll_pwait 2 ready, maxevents=1: 1", v == 1, v);
  ck("  guard bytes around [events, events+16) untouched", gok(buf, 32, 16, sizeof(buf) - 48), 0);

  // Errors: EBADF, EINVAL, EFAULT, EINTR
  v = sc6(NR_EPOLL_PWAIT, (ul)closed_fd(), (ul)(buf + 32), 2, 0, 0, 8);
  ck("epoll_pwait closed epfd: EBADF", v == -EBADF, v);

  v = sc6(NR_EPOLL_PWAIT, (ul)p1[0], (ul)(buf + 32), 2, 0, 0, 8);
  ck("epoll_pwait non-epoll fd: EINVAL", v == -EINVAL, v);

  v = sc6(NR_EPOLL_PWAIT, (ul)ep, (ul)(buf + 32), 0, 0, 0, 8);
  ck("epoll_pwait maxevents=0: EINVAL", v == -EINVAL, v);

  v = sc6(NR_EPOLL_PWAIT, (ul)ep, (ul)(buf + 32), ALL32, 0, 0, 8);
  ck("epoll_pwait maxevents=-1: EINVAL", v == -EINVAL, v);

  v = sc6(NR_EPOLL_PWAIT, (ul)ep, (ul)(buf + 32), HI, 0, 0, 8);
  ck("epoll_pwait maxevents=0|HI: EINVAL", v == -EINVAL, v);

  v = sc6(NR_EPOLL_PWAIT, (ul)ep, 8, 2, 0, 0, 8);
  ck("epoll_pwait bad events addr with ready fd: EFAULT", v == -EFAULT, v);

  close(p1[0]); close(p1[1]); close(p2[0]); close(p2[1]); close(ep);
  child("epoll_pwait EINTR", child_epoll_pwait_eintr);
}

// ---------- 14. shutdown (Fd.lean: shutdownRow) ----------
static int child_shutdown_sigio(void) {
  bad = 0;
  int sv[2];
  if (socketpair(AF_UNIX, SOCK_STREAM, 0, sv) < 0) { skip("shutdown SIGIO", "socketpair refused", -errno); return 0; }
  int br = block_sig(SIGIO);
  if (br < 0) { ck("shutdown SIGIO block", 0, br); close(sv[0]); close(sv[1]); return bad; }
  if (fcntl(sv[1], F_SETOWN, getpid()) < 0 || fcntl(sv[1], F_SETFL, O_ASYNC) < 0) {
    skip("shutdown O_ASYNC SIGIO", "F_SETOWN/O_ASYNC refused", -errno);
    close(sv[0]); close(sv[1]); return 0;
  }
  sigset_t pb, pa;
  int sb = pend_snap(&pb);
  // Fd.lean: shutdownRow allows SIGIO (29)
  long v = sc6(NR_SHUTDOWN, (ul)sv[0], SHUT_WR, 0, 0, 0, 0);
  int sa = pend_snap(&pa);
  int ps = pend(SIGIO);
  ck("shutdown(SHUT_WR) with O_ASYNC on peer: 0", v == 0, v);
  ck("  shutdown SIGIO pending (measured 1) and others unchanged",
     sb && sa && pend_same_except(&pb, &pa, SIGIO, 0) && ps == 1, ps);
  close(sv[0]); close(sv[1]);
  return bad;
}

static void t_shutdown(void) {
  int sv[2];
  if (socketpair(AF_UNIX, SOCK_STREAM, 0, sv) < 0) {
    skip("shutdown tests", "socketpair refused", -errno);
    return;
  }
  // Fd.lean: shutdownRow, ok => v = 0, upper 32 bits ignored
  long v = sc6(NR_SHUTDOWN, (ul)sv[0] | HI, (ul)SHUT_RD | HI, 0, 0, 0, 0);
  ck("shutdown(sv[0]|HI, SHUT_RD|HI): 0", v == 0, v);
  v = sc6(NR_SHUTDOWN, (ul)sv[0], SHUT_WR, 0, 0, 0, 0);
  ck("shutdown(sv[0], SHUT_WR): 0", v == 0, v);
  v = sc6(NR_SHUTDOWN, (ul)sv[1], SHUT_RDWR, 0, 0, 0, 0);
  ck("shutdown(sv[1], SHUT_RDWR): 0", v == 0, v);

  // Errors in shutdownRow: EACCES, EBADF, EINVAL, ENOTCONN, ENOTSOCK, EOPNOTSUPP
  v = sc6(NR_SHUTDOWN, (ul)sv[0], 3, 0, 0, 0, 0);
  ck("shutdown bad how=3: EINVAL", v == -EINVAL, v);
  v = sc6(NR_SHUTDOWN, (ul)sv[0], ALL32, 0, 0, 0, 0);
  ck("shutdown bad how=-1: EINVAL", v == -EINVAL, v);
  close(sv[1]);
  // Probe shutdown after closing peer
  v = sc6(NR_SHUTDOWN, (ul)sv[0], SHUT_WR, 0, 0, 0, 0);
  ck("shutdown after peer closed: 0", v == 0, v);
  close(sv[0]);

  v = sc6(NR_SHUTDOWN, (ul)closed_fd(), SHUT_RDWR, 0, 0, 0, 0);
  ck("shutdown closed fd: EBADF", v == -EBADF, v);

  int pp[2]; if (pipe(pp) == 0) {
    v = sc6(NR_SHUTDOWN, (ul)pp[0], SHUT_RDWR, 0, 0, 0, 0);
    ck("shutdown on pipe: ENOTSOCK", v == -ENOTSOCK, v);
    close(pp[0]); close(pp[1]);
  }

  child("shutdown SIGIO", child_shutdown_sigio);
}

// ---------- 15. writev (Fd.lean: writevRow, Write.lean: WriteErrPost) ----------
static int child_writev_pipe_sigs(void) {
  bad = 0;
  int p[2]; if (pipe(p) < 0) { ck("writev pipe setup", 0, -errno); return bad; }
  char big[32768]; memset(big, 'Z', sizeof(big));
  struct iovec iov[2] = { { big, 10 }, { big + 10, 10 } };
  long n0 = 0, n1 = 0;
  ssize_t k;
  if (fcntl(p[0], F_SETFL, O_NONBLOCK) < 0 || fcntl(p[1], F_SETFL, O_NONBLOCK) < 0) {
    ck("writev pipe fcntl nonblock", 0, -errno); close(p[0]); close(p[1]); return bad;
  }
  while ((k = write(p[1], big, sizeof(big))) > 0) n0 += (long)k;
  int fill_ok = (k < 0 && errno == EAGAIN && n0 > 0);
  if (!fill_ok) ck("writev EAGAIN pipe fill", 0, k < 0 ? -errno : n0);

  // Fd.lean: writevRow / WriteErrPost: EAGAIN adds 0 bytes.
  long v = sc6(NR_WRITEV, (ul)p[1], (ul)iov, 2, 0, 0, 0);
  ck("writev full nonblocking pipe: EAGAIN", v == -EAGAIN, v);
  char drain[8192];
  while ((k = read(p[0], drain, sizeof(drain))) > 0) n1 += (long)k;
  ck("  writev EAGAIN added 0 bytes", k < 0 && errno == EAGAIN && n0 == n1, n1 - n0);

  n0 = n1 = 0;
  while ((k = write(p[1], big, sizeof(big))) > 0) n0 += (long)k;
  if (!(k < 0 && errno == EAGAIN && n0 > 0) || fcntl(p[1], F_SETFL, 0) < 0) {
    ck("writev EINTR pipe setup", 0, -errno); close(p[0]); close(p[1]); return bad;
  }
  int tr = arm_eintr_timer();
  if (tr < 0) { ck("writev EINTR timer setup", 0, tr); close(p[0]); close(p[1]); return bad; }
  v = sc6(NR_WRITEV, (ul)p[1], (ul)iov, 2, 0, 0, 0);
  disarm_eintr_timer();
  ck("writev full blocking pipe interrupted: EINTR", v == -EINTR, v);
  while ((k = read(p[0], drain, sizeof(drain))) > 0) n1 += (long)k;
  ck("  writev EINTR added 0 bytes", k < 0 && errno == EAGAIN && n0 == n1, n1 - n0);

  n0 = n1 = 0;
  if (fcntl(p[1], F_SETFL, O_NONBLOCK) < 0) { ck("writev partial fcntl", 0, -errno); close(p[0]); close(p[1]); return bad; }
  while ((k = write(p[1], big, sizeof(big))) > 0) n0 += (long)k;
  if (!(k < 0 && errno == EAGAIN && n0 > 0) || fcntl(p[1], F_SETFL, 0) < 0) {
    ck("writev partial fill setup", 0, -errno); close(p[0]); close(p[1]); return bad;
  }
  ssize_t freed = read(p[0], drain, sizeof(drain));
  if (freed <= 0) { ck("writev partial drain", 0, freed < 0 ? -errno : 0); close(p[0]); close(p[1]); return bad; }
  struct iovec big_iov[2] = { { big, 32768 }, { big, 32768 } };
  tr = arm_eintr_timer();
  if (tr < 0) { ck("writev partial timer setup", 0, tr); close(p[0]); close(p[1]); return bad; }
  v = sc6(NR_WRITEV, (ul)p[1], (ul)big_iov, 2, 0, 0, 0);
  disarm_eintr_timer();
  while ((k = read(p[0], drain, sizeof(drain))) > 0) n1 += (long)k;
  ck("writev partial room interrupted: exact freed count", v == (long)freed, v);
  ck("  exact byte count added to pipe", k < 0 && errno == EAGAIN && n1 == n0 - (long)freed + v, n1 - (n0 - (long)freed));

  // O_ASYNC SIGIO
  int br1 = block_sig(SIGIO), br2 = block_sig(SIGPIPE);
  if (br1 < 0 || br2 < 0) { ck("writev block SIGIO/SIGPIPE", 0, br1 < 0 ? br1 : br2); close(p[0]); close(p[1]); return bad; }
  if (fcntl(p[0], F_SETOWN, getpid()) == 0 && fcntl(p[0], F_SETFL, O_ASYNC) == 0) {
    sigset_t pb, pa;
    int sb = pend_snap(&pb);
    v = sc6(NR_WRITEV, (ul)p[1], (ul)iov, 2, 0, 0, 0);
    int sa = pend_snap(&pa);
    int ps = pend(SIGIO);
    ck("writev with O_ASYNC on read end: 20", v == 20, v);
    ck("  writev SIGIO pending (measured 1) and others unchanged",
       sb && sa && pend_same_except(&pb, &pa, SIGIO, 0) && ps == 1, ps);
  } else {
    skip("writev O_ASYNC SIGIO", "F_SETOWN/O_ASYNC refused", -errno);
  }

  // EPIPE + SIGPIPE pending
  drain_sig(SIGPIPE);
  close(p[0]);
  v = sc6(NR_WRITEV, (ul)p[1], (ul)iov, 2, 0, 0, 0);
  ck("writev pipe without reader: EPIPE", v == -EPIPE, v);
  int sp = pend(SIGPIPE);
  ck("  SIGPIPE pending after EPIPE", sp == 1, sp);
  close(p[1]);
  return bad;
}

static int child_writev_fsize(void) {
  bad = 0;
  char fp[256]; pjoin(fp, sizeof(fp), "fsize_file");
  int fd = open(fp, O_RDWR | O_CREAT | O_TRUNC, 0600);
  if (fd < 0) { ck("writev RLIMIT_FSIZE open", 0, -errno); return bad; }
  struct rlimit orig;
  if (getrlimit(RLIMIT_FSIZE, &orig) < 0 || orig.rlim_cur < 10) {
    skip("writev RLIMIT_FSIZE", "initial limit too small or unreadable", 0);
    close(fd); return 0;
  }
  int br = block_sig(SIGXFSZ);
  if (br < 0) { ck("writev RLIMIT_FSIZE block SIGXFSZ", 0, br); close(fd); return bad; }
  struct rlimit rl = { 10, orig.rlim_max };
  if (setrlimit(RLIMIT_FSIZE, &rl) < 0) {
    skip("writev RLIMIT_FSIZE", "setrlimit refused", -errno);
    close(fd); return 0;
  }
  drain_sig(SIGXFSZ);

  char a[8] = "12345678", b[8] = "abcdefgh";
  struct iovec iov[2] = { { a, 8 }, { b, 8 } };
  // Partial write across RLIMIT_FSIZE=10 from offset 0:
  // Fd.lean: writevRow on .ok allows ONLY SIGPIPE (13) and SIGIO (29), NOT SIGXFSZ (25)!
  sigset_t pb, pa;
  int sb = pend_snap(&pb);
  long v = sc6(NR_WRITEV, (ul)fd, (ul)iov, 2, 0, 0, 0);
  int sa = pend_snap(&pa);
  int first_pending = pend(SIGXFSZ);
  drain_sig(SIGXFSZ);
  long second = sc6(NR_WRITEV, (ul)fd, (ul)iov, 2, 0, 0, 0);
  int second_pending = pend(SIGXFSZ);
  int restored = (setrlimit(RLIMIT_FSIZE, &orig) == 0);
  drain_sig(SIGXFSZ);
  if (!restored) { ck("writev RLIMIT_FSIZE restore", 0, -errno); close(fd); return bad; }
  ck("writev spanning RLIMIT_FSIZE=10: 10", v == 10, v);
  char got[16];
  off_t sk = lseek(fd, 0, SEEK_SET);
  ssize_t rn = sk == 0 ? read(fd, got, sizeof(got)) : -1;
  ck("  writev spanning RLIMIT_FSIZE=10 wrote exact 10 bytes",
     rn == 10 && memcmp(got, "12345678ab", 10) == 0, rn);
  if (v >= 0)
    ck("  on .ok partial writev, SIGXFSZ and other forbidden signals not pending",
       sb && sa && pend_same_except(&pb, &pa, SIGPIPE, SIGIO) && first_pending == 0, first_pending);
  ck("writev at RLIMIT_FSIZE: EFBIG", second == -EFBIG, second);
  ck("  SIGXFSZ pending after EFBIG (allowed by WriteErrPost)", second_pending == 1, second_pending);
  close(fd);
  return bad;
}

static void t_writev(void) {
  int pp[2]; if (pipe(pp) < 0) _exit(2);
  char s1[4] = "foo", s2[4] = "bar";
  struct iovec iov[2] = { { s1, 3 }, { s2, 3 } };
  struct iovec iov_copy[2]; memcpy(iov_copy, iov, sizeof(iov));

  // Fd.lean: writevRow, fdArg reads low 32 bits, e.writes = []
  long v = sc6(NR_WRITEV, (ul)pp[1] | HI, (ul)iov, 2, 0, 0, 0);
  ck("writev(fd|HI, 2 iovs): 6", v == 6, v);
  ck("  iovec and data untouched (writes=[])",
     memcmp(iov, iov_copy, sizeof(iov)) == 0 && memcmp(s1, "foo", 3) == 0 && memcmp(s2, "bar", 3) == 0, 0);
  close(pp[1]);
  char got[16] = {0};
  ssize_t rn = read(pp[0], got, sizeof(got));
  ssize_t eof_r = read(pp[0], got, 1);
  ck("  exact bytes read back (no trailing bytes)", rn == 6 && eof_r == 0 && memcmp(got, "foobar", 6) == 0, rn);
  close(pp[0]);

  // Fd.lean writevRow: discard object allows success, writeErrnos includes ENOSPC.
  int nfd = open("/dev/null", O_WRONLY);
  if (nfd >= 0) {
    v = sc6(NR_WRITEV, (ul)nfd, (ul)iov, 2, 0, 0, 0);
    ck("writev to /dev/null: 6", v == 6, v);
    close(nfd);
  } else skip("writev /dev/null", "refused", -errno);
  int ffd = open("/dev/full", O_WRONLY);
  if (ffd >= 0) {
    v = sc6(NR_WRITEV, (ul)ffd, (ul)iov, 2, 0, 0, 0);
    ck("writev to /dev/full: ENOSPC", v == -ENOSPC, v);
    close(ffd);
  } else skip("writev /dev/full", "refused", -errno);

  // Non-writable fds: O_RDONLY (iovcnt=1 and iovcnt=0!), O_PATH (iovcnt=1 and iovcnt=0!), closed
  char p[256]; pjoin(p, sizeof(p), "reg");
  int rofd = open(p, O_RDONLY);
  // Fd.lean: writevRow ok requires d.writable = true
  v = sc6(NR_WRITEV, (ul)rofd, (ul)iov, 1, 0, 0, 0);
  ck("writev O_RDONLY (iovcnt=1): EBADF", v == -EBADF, v);
  v = sc6(NR_WRITEV, (ul)rofd, (ul)iov, 0, 0, 0, 0);
  ck("writev O_RDONLY (iovcnt=0): EBADF", v == -EBADF, v);
  close(rofd);

  int pfd = open(p, O_PATH);
  v = sc6(NR_WRITEV, (ul)pfd, (ul)iov, 1, 0, 0, 0);
  ck("writev O_PATH (iovcnt=1): EBADF", v == -EBADF, v);
  v = sc6(NR_WRITEV, (ul)pfd, (ul)iov, 0, 0, 0, 0);
  ck("writev O_PATH (iovcnt=0): EBADF", v == -EBADF, v);
  close(pfd);

  v = sc6(NR_WRITEV, (ul)closed_fd(), (ul)iov, 1, 0, 0, 0);
  ck("writev closed fd: EBADF", v == -EBADF, v);

  // EFAULT & EINVAL
  int wfd = open(p, O_WRONLY);
  v = sc6(NR_WRITEV, (ul)wfd, 8, 1, 0, 0, 0);
  ck("writev bad iov addr: EFAULT", v == -EFAULT, v);
  v = sc6(NR_WRITEV, (ul)wfd, (ul)iov, (ul)-1L, 0, 0, 0);
  ck("writev iovcnt=-1: EINVAL", v == -EINVAL, v);
  v = sc6(NR_WRITEV, (ul)wfd, (ul)iov, 1025, 0, 0, 0);
  ck("writev iovcnt=1025: EINVAL", v == -EINVAL, v);
  v = sc6(NR_WRITEV, (ul)wfd, (ul)iov, 1UL | HI, 0, 0, 0);
  // writevRow leaves the count opaque; the returned bytes must be allowed.
  ck("writev iovcnt=1|HI: 3", v == 3, v);
  off_t pos = lseek(wfd, 0, SEEK_CUR);
  ck("  writev high count advanced offset to 3", pos == 3, (long)pos);
  close(wfd);
  int verify_fd = open(p, O_RDONLY);
  char full_bytes[32];
  ssize_t read_count = verify_fd >= 0 ? read(verify_fd, full_bytes, sizeof(full_bytes)) : -1;
  ck("  writev high count: exact 3 bytes overwritten (no extra bytes)",
     read_count == 22 && memcmp(full_bytes, "foolo_world_0123456789", 22) == 0, read_count);
  if (verify_fd >= 0) close(verify_fd);

  child("writev pipe/signals", child_writev_pipe_sigs);
  child("writev RLIMIT_FSIZE", child_writev_fsize);
}

// ---------- 16. getdents64 (Fd.lean: getdents64Row) ----------
static int child_getdents64_sigio(void) {
  bad = 0;
  char nd[256]; pjoin(nd, sizeof(nd), "notify_dir");
  int dfd = open(nd, O_RDONLY | O_DIRECTORY);
  if (dfd < 0) { ck("getdents64 SIGIO open dir", 0, -errno); return bad; }
  int br = block_sig(SIGIO);
  if (br < 0) { ck("getdents64 SIGIO block", 0, br); close(dfd); return bad; }
  if (fcntl(dfd, F_NOTIFY, DN_ACCESS | DN_MULTISHOT) < 0) {
    skip("getdents64 F_NOTIFY SIGIO", "F_NOTIFY refused", -errno);
    close(dfd); return 0;
  }
  unsigned char buf[640];
  gfill(buf, sizeof(buf));
  sigset_t pb, pa;
  int sb = pend_snap(&pb);
  // Fd.lean: getdents64Row allows SIGIO (29), outRead bounds n <= count
  long v = sc6(NR_GETDENTS64, (ul)dfd, (ul)(buf + 64), 512, 0, 0, 0);
  int sa = pend_snap(&pa);
  int ps = pend(SIGIO);
  ck("getdents64 in F_NOTIFY dir: 96 (<= 512)", v == 96, v);
  ck("  guard bytes around [dirp, dirp+512) untouched", gok(buf, 64, 512, sizeof(buf) - 576), 0);
  ck("  getdents64 SIGIO pending (measured 1) and others unchanged",
     sb && sa && pend_same_except(&pb, &pa, SIGIO, 0) && ps == 1, ps);
  close(dfd);
  return bad;
}

static void t_getdents64(void) {
  char sd[256]; pjoin(sd, sizeof(sd), "subdir");
  int dfd = open(sd, O_RDONLY | O_DIRECTORY);
  unsigned char buf[640];

  // Fd.lean: getdents64Row, outRead 1 2 compares against full X2; 512 is local buffer capacity
  gfill(buf, sizeof(buf));
  long v = sc6(NR_GETDENTS64, (ul)dfd | HI, (ul)(buf + 64), 512UL | HI, 0, 0, 0);
  ck("getdents64(dfd|HI, 512|HI): 96 (512-byte local buffer)", v == 96, v);
  ck("  guard bytes around [dirp, dirp+512) untouched", gok(buf, 64, 512, sizeof(buf) - 576), 0);

  // Drain to EOF, bounding steps and checking count/guards each time
  int step_ok = 1;
  for (int step = 0; step < 64; step++) {
    gfill(buf, sizeof(buf));
    v = sc6(NR_GETDENTS64, (ul)dfd, (ul)(buf + 64), 512, 0, 0, 0);
    if (!gok(buf, 64, 512, sizeof(buf) - 576) || v > 512) step_ok = 0;
    if (v <= 0) break;
  }
  ck("getdents64 at EOF: 0 (all steps <= 512 and guarded)", step_ok && v == 0, v);

  // Errors: EINVAL (small buf), EFAULT, EBADF, ENOTDIR
  lseek(dfd, 0, SEEK_SET);
  v = sc6(NR_GETDENTS64, (ul)dfd, (ul)(buf + 64), 8, 0, 0, 0);
  ck("getdents64 tiny count=8: EINVAL", v == -EINVAL, v);

  lseek(dfd, 0, SEEK_SET);
  v = sc6(NR_GETDENTS64, (ul)dfd, 8, 512, 0, 0, 0);
  ck("getdents64 bad dirp: EFAULT", v == -EFAULT, v);
  close(dfd);

  v = sc6(NR_GETDENTS64, (ul)closed_fd(), (ul)(buf + 64), 512, 0, 0, 0);
  ck("getdents64 closed fd: EBADF", v == -EBADF, v);

  int pfd = open(sd, O_PATH);
  v = sc6(NR_GETDENTS64, (ul)pfd, (ul)(buf + 64), 512, 0, 0, 0);
  ck("getdents64 O_PATH fd: EBADF", v == -EBADF, v);
  close(pfd);

  char rp[256]; pjoin(rp, sizeof(rp), "reg");
  int rfd = open(rp, O_RDONLY);
  v = sc6(NR_GETDENTS64, (ul)rfd, (ul)(buf + 64), 512, 0, 0, 0);
  ck("getdents64 regular file: ENOTDIR", v == -ENOTDIR, v);
  close(rfd);

  // Unlinked dir -> ENOENT on this filesystem (outRead anyErrno permits both 0 and ENOENT)
  char ud[256]; pjoin(ud, sizeof(ud), "unlinked_dir");
  if (mkdir(ud, 0700) == 0) {
    int ufd = open(ud, O_RDONLY | O_DIRECTORY);
    int rm = rmdir(ud);
    if (ufd < 0 || rm < 0) {
      ck("getdents64 unlinked dir setup", 0, ufd < 0 ? ufd : -errno);
    } else {
      v = sc6(NR_GETDENTS64, (ul)ufd, (ul)(buf + 64), 512, 0, 0, 0);
      ck("getdents64 unlinked dir: ENOENT", v == -ENOENT, v);
    }
    if (ufd >= 0) close(ufd);
  }

  child("getdents64 SIGIO", child_getdents64_sigio);
}

// ---------- 17. readlinkat (Fd.lean: readlinkatRow) ----------
static void t_readlinkat(void) {
  int dfd = open(tmpdir, O_RDONLY | O_DIRECTORY);
  unsigned char buf[128];
  char longp[4200]; memset(longp, 'a', 4150); longp[4150] = 0;

  // Fd.lean: readlinkatRow, outRead 2 3 => n <= bufsiz, writes in [buf, buf+bufsiz)
  gfill(buf, sizeof(buf));
  long v = sc6(NR_READLINKAT, (ul)(ui)dfd | HI, (ul)"sym", (ul)(buf + 32), 32UL | HI, 0, 0);
  ck("readlinkat(dfd|HI, sym, 32|HI): len(\"reg\")==3", v == 3 && memcmp(buf + 32, "reg", 3) == 0, v);
  ck("  guard bytes around [buf, buf+32) untouched", gok(buf, 32, 32, sizeof(buf) - 64), 0);

  // Truncation: bufsiz = 2 < len("reg")=3; byte at buf+2 MUST NOT be touched!
  gfill(buf, sizeof(buf));
  v = sc6(NR_READLINKAT, (ul)(ui)dfd, (ul)"sym", (ul)(buf + 32), 2, 0, 0);
  ck("readlinkat truncated bufsiz=2: 2", v == 2 && memcmp(buf + 32, "re", 2) == 0, v);
  ck("  guard bytes around [buf, buf+2) untouched (no NUL past bufsiz)", gok(buf, 32, 2, sizeof(buf) - 34), 0);

  // O_PATH|O_NOFOLLOW with empty path ""
  int sfd = openat(dfd, "sym", O_PATH | O_NOFOLLOW);
  if (sfd >= 0) {
    gfill(buf, sizeof(buf));
    v = sc6(NR_READLINKAT, (ul)sfd, (ul)"", (ul)(buf + 32), 16, 0, 0);
    ck("readlinkat(O_PATH symlink, \"\"): 3 (reg)", v == 3 && memcmp(buf + 32, "reg", 3) == 0, v);
    ck("  guard bytes around [buf, buf+16) untouched", gok(buf, 32, 16, sizeof(buf) - 48), 0);
    close(sfd);
  }

  // Errors in readlinkatRow: EACCES, EBADF, EFAULT, EINVAL, EIO, ELOOP, ENAMETOOLONG, ENOENT, ENOMEM, ENOTDIR, EPERM, ESRCH
  v = sc6(NR_READLINKAT, (ul)(ui)dfd, (ul)"reg", (ul)(buf + 32), 32, 0, 0);
  ck("readlinkat regular file: EINVAL", v == -EINVAL, v);
  v = sc6(NR_READLINKAT, (ul)(ui)dfd, (ul)"sym", (ul)(buf + 32), 0, 0, 0);
  ck("readlinkat bufsiz=0: EINVAL", v == -EINVAL, v);
  v = sc6(NR_READLINKAT, (ul)(ui)dfd, (ul)"sym", (ul)(buf + 32), ALL32, 0, 0);
  ck("readlinkat bufsiz=-1: EINVAL", v == -EINVAL, v);
  v = sc6(NR_READLINKAT, (ul)(ui)dfd, (ul)"missing", (ul)(buf + 32), 32, 0, 0);
  ck("readlinkat missing: ENOENT", v == -ENOENT, v);
  v = sc6(NR_READLINKAT, (ul)closed_fd(), (ul)"sym", (ul)(buf + 32), 32, 0, 0);
  ck("readlinkat bad dirfd: EBADF", v == -EBADF, v);
  v = sc6(NR_READLINKAT, (ul)(ui)dfd, 8, (ul)(buf + 32), 32, 0, 0);
  ck("readlinkat bad path: EFAULT", v == -EFAULT, v);
  v = sc6(NR_READLINKAT, (ul)(ui)dfd, (ul)"sym", 8, 32, 0, 0);
  ck("readlinkat bad buf: EFAULT", v == -EFAULT, v);
  v = sc6(NR_READLINKAT, (ul)(ui)dfd, (ul)"reg/x", (ul)(buf + 32), 32, 0, 0);
  ck("readlinkat file as dir: ENOTDIR", v == -ENOTDIR, v);
  v = sc6(NR_READLINKAT, (ul)(ui)dfd, (ul)"loopA/x", (ul)(buf + 32), 32, 0, 0);
  ck("readlinkat symlink loop in parent: ELOOP", v == -ELOOP, v);
  v = sc6(NR_READLINKAT, (ul)(ui)dfd, (ul)longp, (ul)(buf + 32), 32, 0, 0);
  ck("readlinkat long path: ENAMETOOLONG", v == -ENAMETOOLONG, v);
  v = sc6(NR_READLINKAT, (ul)(ui)dfd, (ul)"noaccess_dir/inside", (ul)(buf + 32), 32, 0, 0);
  ck("readlinkat dir mode 0000: EACCES", v == -EACCES, v);

  close(dfd);
}

// ---------- 18. getcwd (Fd.lean: getcwdRow) ----------
static int child_getcwd_special(void) {
  bad = 0;
  int pfd = open(tmpdir, O_RDONLY | O_DIRECTORY);
  if (pfd < 0) { ck("getcwd special open tmpdir", 0, -errno); return bad; }

  // 1) ENOENT on unlinked cwd
  if (mkdirat(pfd, "unlinked_dir", 0700) < 0) {
    ck("getcwd ENOENT mkdirat", 0, -errno);
  } else {
    int ufd = openat(pfd, "unlinked_dir", O_RDONLY | O_DIRECTORY);
    if (ufd < 0 || fchdir(ufd) < 0 || unlinkat(pfd, "unlinked_dir", AT_REMOVEDIR) < 0) {
      ck("getcwd ENOENT setup", 0, -errno);
    } else {
      char b[256];
      // Fd.lean: getcwdRow, err => ENOENT
      long v = sc6(NR_GETCWD, (ul)b, sizeof(b), 0, 0, 0, 0);
      ck("getcwd on unlinked cwd: ENOENT", v == -ENOENT, v);
    }
    if (ufd >= 0) close(ufd);
    if (fchdir(pfd) < 0) { ck("getcwd restore cwd", 0, -errno); close(pfd); return bad; }
  }

  // 2) ENAMETOOLONG when cwd > 4095 bytes (create 45 nested dirs of 100 chars each, then clean up!)
  char seg[101]; memset(seg, 'd', 100); seg[100] = 0;
  int depth = 0;
  while (depth < 45) {
    if (mkdir(seg, 0700) < 0 || chdir(seg) < 0) break;
    depth++;
  }
  if (depth == 45) {
    char big[8192];
    // Fd.lean: getcwdRow, err => ENAMETOOLONG
    long v = sc6(NR_GETCWD, (ul)big, sizeof(big), 0, 0, 0, 0);
    ck("getcwd path > 4096: ENAMETOOLONG", v == -ENAMETOOLONG, v);
  } else {
    skip("getcwd ENAMETOOLONG", "could not create deep dir", depth);
  }
  while (depth > 0) {
    if (chdir("..") < 0) break;
    rmdir(seg);
    depth--;
  }
  close(pfd);
  return bad;
}

static void t_getcwd(void) {
  unsigned char buf[4096 + 128];
  const size_t cap = 4096;
  gfill(buf, sizeof(buf));
  // Fd.lean: getcwdRow, outRead 0 1 => n <= size, writes in [buf, buf+size)
  long v = sc6(NR_GETCWD, (ul)(buf + 64), cap, 0, 0, 0, 0);
  struct stat st_dot, st_got;
  int path_ok = (v > 1 && v <= (long)cap && buf[64 + v - 1] == 0 && buf[64] == '/' &&
                 stat(".", &st_dot) == 0 && stat((const char *)(buf + 64), &st_got) == 0 &&
                 st_dot.st_dev == st_got.st_dev && st_dot.st_ino == st_got.st_ino);
  ck("getcwd(4096): 1 < n <= 4096, NUL-terminated, names cwd", path_ok, v);
  ck("  guard bytes around [buf, buf+4096) untouched", gok(buf, 64, cap, 64), 0);

  // Exact fit: size = v
  long v2;
  if (v > 1 && v <= (long)cap) {
    gfill(buf, sizeof(buf));
    v2 = sc6(NR_GETCWD, (ul)(buf + 64), (ul)v, 0, 0, 0, 0);
    ck("getcwd(exact size): == n", v2 == v, v2);
    ck("  guard bytes around [buf, buf+n) untouched", gok(buf, 64, (size_t)v, sizeof(buf) - 64 - (size_t)v), 0);

    // Errors in getcwdRow: ERANGE, EFAULT, ENOENT, ENOMEM, ENAMETOOLONG
    v2 = sc6(NR_GETCWD, (ul)(buf + 64), (ul)(v - 1), 0, 0, 0, 0);
    ck("getcwd(size = n-1): ERANGE", v2 == -ERANGE, v2);
  } else {
    ck("getcwd(exact size): skipped due to failed initial query", 0, v);
    ck("  guard bytes around [buf, buf+n) untouched", 0, v);
    ck("getcwd(size = n-1): ERANGE", 0, v);
  }

  v2 = sc6(NR_GETCWD, (ul)(buf + 64), 0, 0, 0, 0, 0);
  ck("getcwd(size = 0): ERANGE", v2 == -ERANGE, v2);

  v2 = sc6(NR_GETCWD, 0, 0, 0, 0, 0, 0);
  ck("getcwd(NULL, 0): ERANGE", v2 == -ERANGE, v2);

  v2 = sc6(NR_GETCWD, 8, 512, 0, 0, 0, 0);
  ck("getcwd bad buf: EFAULT", v2 == -EFAULT, v2);

  child("getcwd ENOENT/ENAMETOOLONG", child_getcwd_special);
}

// ---------- 19. faccessat (Fd.lean: faccessatRow) ----------

static void t_faccessat(void) {
  int dfd = open(tmpdir, O_RDONLY | O_DIRECTORY);
  char longp[4200]; memset(longp, 'a', 4150); longp[4150] = 0;

  // Fd.lean: faccessatRow, keepRow (writes=[]), ok => v = 0
  long v = sc6(NR_FACCESSAT, (ul)(ui)dfd | HI, (ul)"reg", (ul)(R_OK | W_OK) | HI, 0, 0, 0);
  ck("faccessat(dfd|HI, reg, R_OK|W_OK|HI): 0", v == 0, v);
  v = sc6(NR_FACCESSAT, (ul)(ui)AT_FDCWD | HI, (ul)tmpdir, (ul)(F_OK | X_OK) | HI, 0, 0, 0);
  ck("faccessat(AT_FDCWD|HI, tmpdir, F_OK|X_OK|HI): 0", v == 0, v);

  // Errors in faccessatRow: EACCES, EBADF, EFAULT, EINVAL, EIO, ELOOP, ENAMETOOLONG, ENOENT, ENOMEM, ENOTDIR, EROFS, ETXTBSY, EPERM, ESRCH
  v = sc6(NR_FACCESSAT, (ul)(ui)dfd, (ul)"ro_file", W_OK, 0, 0, 0);
  ck("faccessat W_OK on 0400 file: EACCES", v == -EACCES, v);
  v = sc6(NR_FACCESSAT, (ul)(ui)dfd, (ul)"noaccess_file", R_OK, 0, 0, 0);
  ck("faccessat R_OK on 0000 file: EACCES", v == -EACCES, v);
  v = sc6(NR_FACCESSAT, (ul)(ui)dfd, (ul)"missing", F_OK, 0, 0, 0);
  ck("faccessat missing: ENOENT", v == -ENOENT, v);
  v = sc6(NR_FACCESSAT, (ul)closed_fd(), (ul)"reg", F_OK, 0, 0, 0);
  ck("faccessat bad dirfd: EBADF", v == -EBADF, v);
  v = sc6(NR_FACCESSAT, (ul)(ui)dfd, 8, F_OK, 0, 0, 0);
  ck("faccessat bad path: EFAULT", v == -EFAULT, v);
  v = sc6(NR_FACCESSAT, (ul)(ui)dfd, (ul)"reg", 0x10, 0, 0, 0);
  ck("faccessat bad mode 0x10: EINVAL", v == -EINVAL, v);
  v = sc6(NR_FACCESSAT, (ul)(ui)dfd, (ul)"reg/x", F_OK, 0, 0, 0);
  ck("faccessat file as dir: ENOTDIR", v == -ENOTDIR, v);
  v = sc6(NR_FACCESSAT, (ul)(ui)dfd, (ul)"loopA", F_OK, 0, 0, 0);
  ck("faccessat symlink loop: ELOOP", v == -ELOOP, v);
  v = sc6(NR_FACCESSAT, (ul)(ui)dfd, (ul)longp, F_OK, 0, 0, 0);
  ck("faccessat long path: ENAMETOOLONG", v == -ENAMETOOLONG, v);
  v = sc6(NR_FACCESSAT, (ul)(ui)AT_FDCWD, (ul)"/proc/self/exe", W_OK, 0, 0, 0);
  // faccessatRow permits 0 as well as all listed errors.
  ck("faccessat W_OK on own executable: 0", v == 0, v);

  close(dfd);
}

// ---------- Cross-cutting: check rules that forbid SIGIO (e.k' = i.k) under F_NOTIFY ----------
static int child_no_sigio_under_fnotify(void) {
  bad = 0;
  char nd[256], nf[256];
  pjoin(nd, sizeof(nd), "notify_dir");
  pjoin(nf, sizeof(nf), "notify_dir/f");
  int dfd = open(nd, O_RDONLY | O_DIRECTORY);
  int ffd = open(nf, O_RDWR);
  if (dfd < 0 || ffd < 0) {
    ck("no-SIGIO setup open", 0, -errno);
    if (dfd >= 0) close(dfd);
    if (ffd >= 0) close(ffd);
    return bad;
  }

  int br = block_sig(SIGIO);
  if (br < 0) { ck("no-SIGIO block SIGIO", 0, br); close(ffd); close(dfd); return bad; }
  if (fcntl(dfd, F_NOTIFY, DN_ACCESS | DN_MODIFY | DN_CREATE | DN_DELETE | DN_RENAME | DN_ATTRIB | DN_MULTISHOT) < 0) {
    skip("no-SIGIO checks under F_NOTIFY", "F_NOTIFY refused", -errno);
    close(ffd); close(dfd); return 0;
  }

  struct stat st;
  unsigned char b[4096 + 128];
  const size_t bcap = 4096;
  sigset_t before, after;
  int sb, sa, ps;

  // Fstat.lean: fstatRow has e.k' = i.k (no SIGIO or other pending change)
  drain_sig(SIGIO);
  sb = pend_snap(&before);
  long v = sc6(NR_FSTAT, (ul)ffd, (ul)&st, 0, 0, 0, 0);
  sa = pend_snap(&after); ps = pend(SIGIO);
  ck("fstat under F_NOTIFY: 0 and pending unchanged",
     v == 0 && sb && sa && pend_same(&before, &after) && ps == 0, ps);

  // Fstat.lean: newfstatatRow has e.k' = i.k (no SIGIO or other pending change)
  drain_sig(SIGIO);
  sb = pend_snap(&before);
  v = sc6(NR_NEWFSTATAT, (ul)dfd, (ul)"f", (ul)&st, 0, 0, 0);
  sa = pend_snap(&after); ps = pend(SIGIO);
  ck("newfstatat under F_NOTIFY: 0 and pending unchanged",
     v == 0 && sb && sa && pend_same(&before, &after) && ps == 0, ps);

  // Fd.lean: readlinkatRow has e.k' = i.k and outRead bound
  drain_sig(SIGIO);
  gfill(b, sizeof(b));
  sb = pend_snap(&before);
  v = sc6(NR_READLINKAT, (ul)dfd, (ul)"s", (ul)(b + 64), bcap, 0, 0);
  sa = pend_snap(&after); ps = pend(SIGIO);
  ck("readlinkat under F_NOTIFY: 1 (f), guarded, pending unchanged",
     v == 1 && b[64] == 'f' && gok(b, 64, bcap, 64) &&
     sb && sa && pend_same(&before, &after) && ps == 0, v);

  // Fd.lean: faccessatRow has e.k' = i.k (no SIGIO or other pending change)
  drain_sig(SIGIO);
  sb = pend_snap(&before);
  v = sc6(NR_FACCESSAT, (ul)dfd, (ul)"f", R_OK, 0, 0, 0);
  sa = pend_snap(&after); ps = pend(SIGIO);
  ck("faccessat under F_NOTIFY: 0 and pending unchanged",
     v == 0 && sb && sa && pend_same(&before, &after) && ps == 0, ps);

  // Fd.lean: lseekRow has e.k' = i.k (no SIGIO or other pending change)
  drain_sig(SIGIO);
  sb = pend_snap(&before);
  v = sc6(NR_LSEEK, (ul)ffd, 0, SEEK_END, 0, 0, 0);
  sa = pend_snap(&after); ps = pend(SIGIO);
  ck("lseek under F_NOTIFY: 14 and pending unchanged",
     v == 14 && sb && sa && pend_same(&before, &after) && ps == 0, v);

  // Fd.lean: fcntlRow has e.k' = i.k (no SIGIO or other pending change)
  drain_sig(SIGIO);
  sb = pend_snap(&before);
  v = sc6(NR_FCNTL, (ul)ffd, F_GETFL, 0, 0, 0, 0);
  sa = pend_snap(&after); ps = pend(SIGIO);
  ck("fcntl(F_GETFL) under F_NOTIFY: O_RDWR|0x20000 and pending unchanged",
     v == (O_RDWR | 0x20000) && sb && sa && pend_same(&before, &after) && ps == 0, v);

  // Fd.lean: getcwdRow has e.k' = i.k and outRead bound
  if (fchdir(dfd) < 0) {
    ck("getcwd under F_NOTIFY fchdir", 0, -errno);
  } else {
    drain_sig(SIGIO);
    gfill(b, sizeof(b));
    sb = pend_snap(&before);
    v = sc6(NR_GETCWD, (ul)(b + 64), bcap, 0, 0, 0, 0);
    sa = pend_snap(&after); ps = pend(SIGIO);
    struct stat st_dot, st_got;
    int ok_cwd = (v > 1 && v <= (long)bcap && b[64] == '/' && b[64 + v - 1] == 0 &&
                  gok(b, 64, bcap, 64) &&
                  stat(".", &st_dot) == 0 && stat((const char *)(b + 64), &st_got) == 0 &&
                  st_dot.st_dev == st_got.st_dev && st_dot.st_ino == st_got.st_ino);
    ck("getcwd under F_NOTIFY: bounded cwd and pending unchanged",
       ok_cwd && sb && sa && pend_same(&before, &after) && ps == 0, v);
  }

  close(ffd); close(dfd);
  return bad;
}

int main(void) {
  setvbuf(stdout, NULL, _IOLBF, 0);
  setup_tmp();

  char p[256], p2[256];
  make_file("reg", "hello_world_0123456789", 0600);
  make_file("ro_file", "readonly", 0400);
  make_file("noaccess_file", "secret", 0000);
  pjoin(p, sizeof(p), "subdir"); mkdir(p, 0700);
  make_file("subdir/a", "a", 0600);
  make_file("subdir/b", "b", 0600);
  pjoin(p, sizeof(p), "noaccess_dir"); mkdir(p, 0700);
  make_file("noaccess_dir/inside", "x", 0600);
  chmod(p, 0000);
  pjoin(p, sizeof(p), "fifo"); mkfifo(p, 0600);
  pjoin(p, sizeof(p), "sym"); if (symlink("reg", p) < 0) { skip("setup sym", "symlink refused", -errno); cleanup_tmp(); return 2; }
  pjoin(p, sizeof(p), "loopA"); pjoin(p2, sizeof(p2), "loopB");
  if (symlink("loopB", p) < 0 || symlink("loopA", p2) < 0) { skip("setup loop", "symlink refused", -errno); cleanup_tmp(); return 2; }
  pjoin(p, sizeof(p), "notify_dir"); mkdir(p, 0700);
  make_file("notify_dir/f", "notify_content", 0600);
  pjoin(p, sizeof(p), "notify_dir/s"); if (symlink("f", p) < 0) { skip("setup notify symlink", "symlink refused", -errno); cleanup_tmp(); return 2; }

  t_openat();
  t_close();
  t_read();
  t_dup();
  t_fcntl();
  t_lseek();
  t_fstat();
  t_newfstatat();
  t_pipe2();
  t_eventfd2();
  t_epoll_create1();
  t_epoll_ctl();
  t_epoll_pwait();
  t_shutdown();
  t_writev();
  t_getdents64();
  t_readlinkat();
  t_getcwd();
  t_faccessat();
  child("no-SIGIO under F_NOTIFY", child_no_sigio_under_fnotify);

  cleanup_tmp();
  printf("%s, %d bad\n", bad ? "NOT AS EXPECTED" : "all as expected", bad);
  return bad != 0;
}
