// B3 (sve-c-37a3): emulated ID-space MRS (CRm 2..7, op2 0..7) on each of cpus 0-19; prints nonzero values and whether all cpus agree
#define _GNU_SOURCE
#include <stdio.h>
#include <sched.h>
#include <string.h>
static void rd(unsigned long *v){
  asm volatile("mrs %0, S3_0_C0_C2_0":"=r"(v[0]));
  asm volatile("mrs %0, S3_0_C0_C2_1":"=r"(v[1]));
  asm volatile("mrs %0, S3_0_C0_C2_2":"=r"(v[2]));
  asm volatile("mrs %0, S3_0_C0_C2_3":"=r"(v[3]));
  asm volatile("mrs %0, S3_0_C0_C2_4":"=r"(v[4]));
  asm volatile("mrs %0, S3_0_C0_C2_5":"=r"(v[5]));
  asm volatile("mrs %0, S3_0_C0_C2_6":"=r"(v[6]));
  asm volatile("mrs %0, S3_0_C0_C2_7":"=r"(v[7]));
  asm volatile("mrs %0, S3_0_C0_C3_0":"=r"(v[8]));
  asm volatile("mrs %0, S3_0_C0_C3_1":"=r"(v[9]));
  asm volatile("mrs %0, S3_0_C0_C3_2":"=r"(v[10]));
  asm volatile("mrs %0, S3_0_C0_C3_3":"=r"(v[11]));
  asm volatile("mrs %0, S3_0_C0_C3_4":"=r"(v[12]));
  asm volatile("mrs %0, S3_0_C0_C3_5":"=r"(v[13]));
  asm volatile("mrs %0, S3_0_C0_C3_6":"=r"(v[14]));
  asm volatile("mrs %0, S3_0_C0_C3_7":"=r"(v[15]));
  asm volatile("mrs %0, S3_0_C0_C4_0":"=r"(v[16]));
  asm volatile("mrs %0, S3_0_C0_C4_1":"=r"(v[17]));
  asm volatile("mrs %0, S3_0_C0_C4_2":"=r"(v[18]));
  asm volatile("mrs %0, S3_0_C0_C4_3":"=r"(v[19]));
  asm volatile("mrs %0, S3_0_C0_C4_4":"=r"(v[20]));
  asm volatile("mrs %0, S3_0_C0_C4_5":"=r"(v[21]));
  asm volatile("mrs %0, S3_0_C0_C4_6":"=r"(v[22]));
  asm volatile("mrs %0, S3_0_C0_C4_7":"=r"(v[23]));
  asm volatile("mrs %0, S3_0_C0_C5_0":"=r"(v[24]));
  asm volatile("mrs %0, S3_0_C0_C5_1":"=r"(v[25]));
  asm volatile("mrs %0, S3_0_C0_C5_2":"=r"(v[26]));
  asm volatile("mrs %0, S3_0_C0_C5_3":"=r"(v[27]));
  asm volatile("mrs %0, S3_0_C0_C5_4":"=r"(v[28]));
  asm volatile("mrs %0, S3_0_C0_C5_5":"=r"(v[29]));
  asm volatile("mrs %0, S3_0_C0_C5_6":"=r"(v[30]));
  asm volatile("mrs %0, S3_0_C0_C5_7":"=r"(v[31]));
  asm volatile("mrs %0, S3_0_C0_C6_0":"=r"(v[32]));
  asm volatile("mrs %0, S3_0_C0_C6_1":"=r"(v[33]));
  asm volatile("mrs %0, S3_0_C0_C6_2":"=r"(v[34]));
  asm volatile("mrs %0, S3_0_C0_C6_3":"=r"(v[35]));
  asm volatile("mrs %0, S3_0_C0_C6_4":"=r"(v[36]));
  asm volatile("mrs %0, S3_0_C0_C6_5":"=r"(v[37]));
  asm volatile("mrs %0, S3_0_C0_C6_6":"=r"(v[38]));
  asm volatile("mrs %0, S3_0_C0_C6_7":"=r"(v[39]));
  asm volatile("mrs %0, S3_0_C0_C7_0":"=r"(v[40]));
  asm volatile("mrs %0, S3_0_C0_C7_1":"=r"(v[41]));
  asm volatile("mrs %0, S3_0_C0_C7_2":"=r"(v[42]));
  asm volatile("mrs %0, S3_0_C0_C7_3":"=r"(v[43]));
  asm volatile("mrs %0, S3_0_C0_C7_4":"=r"(v[44]));
  asm volatile("mrs %0, S3_0_C0_C7_5":"=r"(v[45]));
  asm volatile("mrs %0, S3_0_C0_C7_6":"=r"(v[46]));
  asm volatile("mrs %0, S3_0_C0_C7_7":"=r"(v[47]));
}
int main(){ unsigned long v0[48],v[48]; int bad=0;
 for(int c=0;c<20;c++){ cpu_set_t s; CPU_ZERO(&s); CPU_SET(c,&s); if(sched_setaffinity(0,sizeof s,&s)){perror("aff");return 1;} sched_yield();
  rd(v); if(c==0) memcpy(v0,v,sizeof v); else if(memcmp(v,v0,sizeof v)){ bad=1; printf("cpu %d differs\n",c);} }
 printf("uniform %d\n", !bad);
 for(int i=0;i<48;i++) if(v0[i]) printf("CRm %d op2 %d 0x%lx\n", 2+i/8, i%8, v0[i]);
 return 0; }
