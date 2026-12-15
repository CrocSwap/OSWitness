/* m9-fd (runtime-arch fork, D1589 B2 slice D): GB10 checks for the B2 descriptor and sched rows.
   Sizes of the uapi structs the rows declare; lowest-free-descriptor allocation (dup, pipe2, eventfd2,
   epoll_create1, F_DUPFD); pipe2 read end first; errno outcomes the Lean errno lists are checked against;
   partial user writes before -EFAULT (getcwd, readlinkat) when the buffer straddles a PROT_NONE page. */
#define _GNU_SOURCE
#include <stdio.h>
#include <string.h>
#include <errno.h>
#include <fcntl.h>
#include <sched.h>
#include <unistd.h>
#include <sys/mman.h>
#include <sys/epoll.h>
#include <sys/eventfd.h>
#include <sys/syscall.h>
#include <sys/socket.h>
static void rc(const char *what, long r) { printf("%-44s ret=%ld errno=%s\n", what, r, r < 0 ? strerrorname_np(errno) : "-"); }
int main(void) {
  printf("sizeof epoll_event=%zu flock=%zu sched_param=%zu f_owner_ex=%zu\n",
         sizeof(struct epoll_event), sizeof(struct flock), sizeof(struct sched_param), sizeof(struct f_owner_ex));
  /* lowest free descriptor: open 3..9, close 4 and 6 */
  int fds[16]; for (int i = 0; i < 7; i++) fds[i] = dup(1);
  printf("dup chain: "); for (int i = 0; i < 7; i++) printf("%d ", fds[i]); printf("\n");
  close(4); close(6);
  rc("dup(1) with 4,6 free -> expect 4", dup(1));
  int p[2]; long r = syscall(SYS_pipe2, p, O_CLOEXEC); printf("pipe2 ret=%ld fds=[%d,%d] (expect [6, next])\n", r, p[0], p[1]);
  close(p[0]); close(p[1]);
  rc("eventfd2(0, EFD_CLOEXEC|EFD_NONBLOCK) lowest", eventfd(0, EFD_CLOEXEC | EFD_NONBLOCK));
  rc("epoll_create1(EPOLL_CLOEXEC) lowest", epoll_create1(EPOLL_CLOEXEC));
  rc("fcntl(1, F_DUPFD, 100) -> expect 100", fcntl(1, F_DUPFD, 100));
  rc("fcntl(1, F_DUPFD_CLOEXEC, 100) -> expect 101", fcntl(1, F_DUPFD_CLOEXEC, 100));
  printf("F_DUPFD=%d F_DUPFD_CLOEXEC=%d\n", F_DUPFD, F_DUPFD_CLOEXEC);
  /* errno outcomes outside the Lean lists */
  int s = socket(AF_UNIX, SOCK_STREAM, 0);
  rc("fcntl(sock, F_SETOWN, 999999999) (ESRCH?)", fcntl(s, F_SETOWN, 999999999));
  rc("dup(fd 999) (EBADF)", dup(999));
  int ep = epoll_create1(0);
  rc("epoll_ctl(ADD, event=(void*)8) (EFAULT?)", epoll_ctl(ep, EPOLL_CTL_ADD, 0, (struct epoll_event *)8));
  rc("mlockall(0) (EINVAL)", mlockall(0));
  rc("shutdown(1 (not socket))", shutdown(1, SHUT_RDWR));
  rc("shutdown(unconnected unix sock)", shutdown(s, SHUT_RDWR));
  cpu_set_t cs; rc("sched_getaffinity(0, sizeof cpu_set_t) bytes", syscall(SYS_sched_getaffinity, 0, sizeof cs, &cs));
  rc("sched_getaffinity(0, 4) (EINVAL if < nr_cpu_ids bits)", syscall(SYS_sched_getaffinity, 0, 4, &cs));
  rc("sched_yield", sched_yield());
  rc("sched_get_priority_max(SCHED_FIFO)", sched_get_priority_max(SCHED_FIFO));
  rc("sched_get_priority_min(SCHED_FIFO)", sched_get_priority_min(SCHED_FIFO));
  rc("sched_get_priority_max(99) (EINVAL)", sched_get_priority_max(99));
  /* partial copy before EFAULT: buffer = last 4 bytes of a RW page followed by a PROT_NONE page */
  char *m = mmap(0, 8192, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  mprotect(m + 4096, 4096, PROT_NONE);
  chdir("/proc/self");  /* cwd longer than 4 bytes */
  char *b = m + 4096 - 4; memset(b, 'X', 4);
  r = syscall(SYS_getcwd, b, 64); printf("getcwd(straddle, 64) ret=%ld errno=%s first4='%.4s' (XXXX = untouched)\n", r, r < 0 ? strerrorname_np(errno) : "-", b);
  memset(b, 'X', 4);
  r = syscall(SYS_readlinkat, AT_FDCWD, "/proc/self/exe", b, 64); printf("readlinkat(straddle, 64) ret=%ld errno=%s first4='%.4s'\n", r, r < 0 ? strerrorname_np(errno) : "-", b);
  return 0;
}
