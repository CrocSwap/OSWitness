#include <stdio.h>
#include <stdint.h>
int main(void){uint64_t c,d,f;
asm volatile("mrs %0, ctr_el0":"=r"(c));asm volatile("mrs %0, dczid_el0":"=r"(d));
asm volatile("mrs %0, cntfrq_el0":"=r"(f));
printf("CTR=0x%llx DCZID=0x%llx CNTFRQ=%llu\n",(unsigned long long)c,(unsigned long long)d,(unsigned long long)f);return 0;}
