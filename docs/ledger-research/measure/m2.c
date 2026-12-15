// D1558 m2: does write() fault in an untouched source page (UserMap change inside a call)?
#define _GNU_SOURCE
#include <stdio.h>
#include <unistd.h>
#include <fcntl.h>
#include <sys/mman.h>
static int res(void *p){ unsigned char v=0; mincore(p,4096,&v); return v&1; }
int main(void){
  char *a=mmap(0,2*4096,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
  int p[2]; pipe(p);
  printf("pipe_before %d\n", res(a)); ssize_t r=write(p[1],a,100); printf("pipe_write ret %zd resident_after %d\n", r, res(a));
  int f=open("/proc/self/exe",O_RDONLY); char *m=mmap(0,4096,PROT_READ,MAP_PRIVATE,f,0);
  int pagemap=open("/proc/self/pagemap",O_RDONLY); unsigned long e;
  pread(pagemap,&e,8,((unsigned long)(a+4096)/4096)*8); printf("pagemap_untouched present %lu\n", e>>63);
  r=write(p[1],a+4096,10); pread(pagemap,&e,8,((unsigned long)(a+4096)/4096)*8); printf("pagemap_after_pipe_write present %lu\n", e>>63);
  pread(pagemap,&e,8,((unsigned long)m/4096)*8); printf("file_map_before present %lu\n", e>>63);
  r=write(p[1],m,10); pread(pagemap,&e,8,((unsigned long)m/4096)*8); printf("file_map_after_write present %lu\n", e>>63);
  return 0;
}
