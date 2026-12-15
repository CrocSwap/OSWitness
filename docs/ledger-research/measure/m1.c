// D1558 ledger measurement m1 (GB10, 7.0.0-1019-nvidia). Each line: key value.
#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <errno.h>
#include <unistd.h>
#include <signal.h>
#include <setjmp.h>
#include <fcntl.h>
#include <sys/mman.h>
#include <sys/socket.h>
#include <sys/auxv.h>
#include <sys/utsname.h>
#include <sys/syscall.h>
#include <linux/rseq.h>
#include <stddef.h>
static sigjmp_buf jb; static volatile int sig;
static void h(int s){ sig=s; siglongjmp(jb,1); }
static int resident(void *p){ unsigned char v=0; if(mincore(p,4096,&v)) return -1; return v&1; }
static int tryread(volatile char *p){ sig=0; if(!sigsetjmp(jb,1)){ (void)*p; return 0; } return sig; }
static int trywrite(volatile char *p){ sig=0; if(!sigsetjmp(jb,1)){ *p=1; return 0; } return sig; }
int main(void){
  struct utsname u; uname(&u); printf("kernel %s\n", u.release);
  signal(SIGSEGV,h); signal(SIGBUS,h); signal(SIGPIPE,SIG_IGN);
  printf("pagesize %ld\n", sysconf(_SC_PAGESIZE));
  // protPerms
  char *x=mmap(0,4096,PROT_EXEC,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
  printf("prot_exec_only_read_signal %d\n", tryread(x));
  char *w=mmap(0,4096,PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
  printf("prot_write_only_read_signal %d write_signal %d\n", tryread(w), trywrite(w));
  char *n0=mmap(0,4096,PROT_NONE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
  printf("prot_none_read_signal %d\n", tryread(n0));
  // lazy anon + zero; write() faulting in its source buffer
  char *a=mmap(0,3*4096,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
  printf("anon_resident_before_touch %d\n", resident(a));
  int fd=open("/dev/null",O_WRONLY);
  ssize_t r=write(fd,a+4096,4096);
  printf("write_from_untouched ret %zd resident_after %d\n", r, resident(a+4096));
  printf("anon_reads_zero %d resident_after_read %d\n", a+0 ? a[2*4096]==0 : -1, resident(a+2*4096));
  // errnos outside the ledger lists
  char *e=mmap(a,4096,PROT_READ,MAP_PRIVATE|MAP_ANONYMOUS|MAP_FIXED_NOREPLACE,-1,0);
  printf("mmap_fixed_noreplace_overlap ret %p errno %d (%s)\n", (void*)e, e==MAP_FAILED?errno:0, e==MAP_FAILED?strerror(errno):"-");
  int s=socket(AF_INET,SOCK_DGRAM,0); errno=0;
  r=write(s,"x",1); printf("write_unconnected_udp ret %zd errno %d (%s)\n", r, errno, strerror(errno));
  int sv[2]; socketpair(AF_UNIX,SOCK_STREAM,0,sv); close(sv[1]); errno=0;
  r=write(sv[0],"x",1); printf("write_peer_closed_unix ret %zd errno %d (%s)\n", r, errno, strerror(errno));
  errno=0; r=write(fd,(void*)8,1); printf("write_bad_buf_devnull ret %zd errno %d\n", r, errno);
  int p[2]; pipe(p); errno=0; r=write(p[1],(void*)8,1); printf("write_bad_buf_pipe ret %zd errno %d\n", r, errno);
  errno=0; r=write(p[1],a,0); printf("write_count0_pipe ret %zd errno %d\n", r, errno);
  // auxv order (as the kernel wrote it)
  FILE *f=fopen("/proc/self/auxv","rb"); unsigned long v[2]; printf("auxv");
  while(fread(v,sizeof v,1,f)==1){ printf(" %lu",v[0]); if(!v[0]) break; } printf("\n");
  printf("AT_RSEQ_FEATURE_SIZE %lu AT_RSEQ_ALIGN %lu AT_MINSIGSTKSZ %lu\n", getauxval(27), getauxval(28), getauxval(51));
  printf("rseq_offsets cpu_id_start %zu cpu_id %zu rseq_cs %zu flags %zu node_id %zu mm_cid %zu\n",
    offsetof(struct rseq,cpu_id_start),offsetof(struct rseq,cpu_id),offsetof(struct rseq,rseq_cs),offsetof(struct rseq,flags),offsetof(struct rseq,node_id),offsetof(struct rseq,mm_cid));
  printf("rseq_cs_offsets start_ip %zu post_commit_offset %zu abort_ip %zu\n",
    offsetof(struct rseq_cs,start_ip),offsetof(struct rseq_cs,post_commit_offset),offsetof(struct rseq_cs,abort_ip));
  printf("nr write %d mmap %d rseq %d clone3 %d\n", SYS_write, SYS_mmap, SYS_rseq, SYS_clone3);
  return 0;
}
