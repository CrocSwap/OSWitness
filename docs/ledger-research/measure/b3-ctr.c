// B3 (sve-c-37a3): CTR_EL0 (not trapped on GB10) on each of cpus 0-19
#define _GNU_SOURCE
#include <stdio.h>
#include <sched.h>
int main(){ unsigned long v, v0=0; int bad=0;
 for(int c=0;c<20;c++){ cpu_set_t s; CPU_ZERO(&s); CPU_SET(c,&s); sched_setaffinity(0,sizeof s,&s); sched_yield();
  asm volatile("mrs %0, ctr_el0":"=r"(v)); if(c==0) v0=v; else if(v!=v0) bad=1; }
 printf("ctr_el0 0x%lx uniform %d\n", v0, !bad); return 0; }
