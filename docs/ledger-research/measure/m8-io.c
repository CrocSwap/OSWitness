/* m8 (B2 slice A): does fstat()/newfstatat() that fails with EFAULT, because statbuf straddles a mapped page and an
   unmapped one, leave a partial struct stat in the mapped part? statbuf = page_end - 64; next page PROT_NONE. */
#define _GNU_SOURCE
#include <stdio.h>
#include <string.h>
#include <errno.h>
#include <unistd.h>
#include <fcntl.h>
#include <sys/mman.h>
#include <sys/syscall.h>
int main(void){
  char *p = mmap(0, 8192, PROT_READ|PROT_WRITE, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0);
  mprotect(p + 4096, 4096, PROT_NONE);
  for (int k = 0; k < 2; k++) {
    char *b = p + 4096 - 64; memset(b, 0xAA, 64);
    long r = k == 0 ? syscall(SYS_fstat, 1, b) : syscall(SYS_newfstatat, AT_FDCWD, "/etc/hostname", b, 0);
    int e = errno, changed = 0; for (int i = 0; i < 64; i++) changed += (unsigned char)b[i] != 0xAA;
    printf("%s: ret=%ld errno=%d bytes_changed_in_mapped_64=%d\n", k ? "newfstatat" : "fstat", r, r < 0 ? e : 0, changed);
  }
  int fd[2]; if (pipe(fd)) return 1; char msg[200]; memset(msg, 'x', 200); if (write(fd[1], msg, 200) != 200) return 1;
  char *b = p + 4096 - 64; memset(b, 0xAA, 64);
  long r = read(fd[0], b, 200); int e = errno, changed = 0; for (int i = 0; i < 64; i++) changed += (unsigned char)b[i] != 0xAA;
  printf("pipe read 200 into 64 mapped bytes: ret=%ld errno=%d bytes_changed_in_mapped_64=%d\n", r, r < 0 ? e : 0, changed);
  int f = open("/etc/os-release", O_RDONLY); memset(b, 0xAA, 64);
  r = read(f, b, 200); e = errno; changed = 0; for (int i = 0; i < 64; i++) changed += (unsigned char)b[i] != 0xAA;
  printf("regular-file read 200 into 64 mapped bytes: ret=%ld errno=%d bytes_changed_in_mapped_64=%d\n", r, r < 0 ? e : 0, changed);
  return 0;
}
