/* m8-query (runtime-arch; uapi sizes: m8-uapi.c, D1589, B2 query rows): struct sizes and edge behaviours of the query calls on
   GB10 (stock 7.0.0-1019-nvidia), by raw syscall so glibc does not intervene. Each line: what, result. */
#define _GNU_SOURCE
#include <stdio.h>
#include <string.h>
#include <signal.h>
#include <time.h>
#include <unistd.h>
#include <errno.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <sys/resource.h>
#include <sys/sysinfo.h>
#include <sys/utsname.h>
#include <linux/time_types.h>
static long sc(long n, long a, long b, long c, long d) { long r = syscall(n, a, b, c, d); return r < 0 ? -errno : r; }
static void on_alrm(int s) { (void)s; }
int main(void) {
  printf("sizeof __kernel_timespec=%zu new_utsname(struct utsname)=%zu rusage=%zu sysinfo=%zu rlimit64=%zu\n",
         sizeof(struct __kernel_timespec), sizeof(struct utsname), sizeof(struct rusage), sizeof(struct sysinfo), sizeof(struct rlimit64) /* glibc */);
  struct __kernel_timespec ts;
  printf("clock_gettime(MONOTONIC, NULL) = %ld\n", sc(SYS_clock_gettime, CLOCK_MONOTONIC, 0, 0, 0));
  printf("clock_getres(MONOTONIC, NULL) = %ld\n", sc(SYS_clock_getres, CLOCK_MONOTONIC, 0, 0, 0));
  printf("clock_gettime(99, &ts) = %ld\n", sc(SYS_clock_gettime, 99, (long)&ts, 0, 0));
  printf("clock_gettime(16 = CLOCK_AUX, &ts) = %ld\n", sc(SYS_clock_gettime, 16, (long)&ts, 0, 0));
  printf("clock_getres(16 = CLOCK_AUX, &ts) = %ld\n", sc(SYS_clock_getres, 16, (long)&ts, 0, 0));
  struct __kernel_timespec req = {0, 1000};
  printf("clock_nanosleep(REALTIME_ALARM=8, 0, 1us, NULL) = %ld\n", sc(SYS_clock_nanosleep, 8, 0, (long)&req, 0));
  printf("clock_nanosleep(THREAD_CPUTIME=3, 0, 1us, NULL) = %ld\n", sc(SYS_clock_nanosleep, 3, 0, (long)&req, 0));
  printf("uname(NULL) = %ld\n", sc(SYS_uname, 0, 0, 0, 0));
  printf("getrusage(5, &ru) = %ld\n", sc(SYS_getrusage, 5, (long)&ts, 0, 0));
  printf("getcpu(NULL, NULL, NULL) = %ld\n", sc(SYS_getcpu, 0, 0, 0, 0));
  printf("prlimit64(0, 1000, NULL, NULL) = %ld\n", sc(SYS_prlimit64, 0, 1000, 0, 0));
  printf("prlimit64(1, RLIMIT_NOFILE, NULL, &old) [pid 1] = %ld\n", sc(SYS_prlimit64, 1, RLIMIT_NOFILE, 0, (long)&ts));
  printf("prlimit64(999999, RLIMIT_NOFILE, NULL, &old) = %ld\n", sc(SYS_prlimit64, 999999, RLIMIT_NOFILE, 0, (long)&ts));
  printf("getrandom(buf, 8, 0x80) = %ld\n", sc(SYS_getrandom, (long)&ts, 8, 0x80, 0));
  printf("getrandom(NULL, 8, 0) = %ld\n", sc(SYS_getrandom, 0, 8, 0, 0));
  printf("getpid=%ld gettid=%ld\n", sc(SYS_getpid, 0, 0, 0, 0), sc(SYS_gettid, 0, 0, 0, 0));
  /* relative sleep interrupted by a handled signal: EINTR and rem written */
  struct sigaction sa; memset(&sa, 0, sizeof sa); sa.sa_handler = on_alrm; sigaction(SIGALRM, &sa, 0);
  struct __kernel_timespec r1 = {2, 0}, rem; memset(&rem, 0xAA, sizeof rem);
  alarm(1);
  long ret = sc(SYS_clock_nanosleep, CLOCK_MONOTONIC, 0, (long)&r1, (long)&rem);
  printf("clock_nanosleep rel 2s, SIGALRM handler at 1s: ret=%ld rem={%lld,%lld} (0xAA.. before)\n", ret, (long long)rem.tv_sec, (long long)rem.tv_nsec);
  /* relative sleep stopped and continued (no handler): the call restarts and returns 0, but rem was written */
  fflush(stdout);
  pid_t c = fork();
  if (c == 0) {
    struct __kernel_timespec r2 = {1, 0}, rem2; memset(&rem2, 0xAA, sizeof rem2);
    long rr = sc(SYS_clock_nanosleep, CLOCK_MONOTONIC, 0, (long)&r2, (long)&rem2);
    unsigned char *p = (unsigned char *)&rem2; int aa = 1; for (unsigned i = 0; i < sizeof rem2; i++) aa &= p[i] == 0xAA;
    printf("clock_nanosleep rel 1s, SIGSTOP+SIGCONT at 0.3s: ret=%ld rem %s {%lld,%lld}\n", rr, aa ? "UNTOUCHED" : "WRITTEN", (long long)rem2.tv_sec, (long long)rem2.tv_nsec);
    fflush(stdout); _exit(0);
  }
  usleep(300000); kill(c, SIGSTOP); usleep(100000); kill(c, SIGCONT); waitpid(c, 0, 0);
  return 0;
}
