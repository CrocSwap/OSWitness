/* m7 (runtime-arch, D1589 B3): is an EL0 read of CTR_EL0 / CNTVCT_EL0 / CNTFRQ_EL0 trapped to the kernel (EC 0x18
   sys64 hook: ctr_read_handler, cntvct_read_handler, cntfrq_read_handler) on GB10, or executed in hardware?
   Control: MIDR_EL1 is known to trap (emulate_id_reg). A trap costs an exception round trip; a hardware read does not.
   Prints ns per read for each register on one A725 core (0) and one X925 core (5). */
#define _GNU_SOURCE
#include <stdio.h>
#include <stdint.h>
#include <sched.h>
#include <time.h>
static double now(void){ struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec*1e9 + t.tv_nsec; }
#define BENCH(reg) ({ uint64_t v = 0, x; double t0 = now(); for (int i = 0; i < 200000; i++) { __asm__ volatile("mrs %0, " reg : "=r"(x)); v ^= x; } (void)v; (now() - t0) / 200000; })
int main(void){
  int cpus[2] = {0, 5};
  for (int k = 0; k < 2; k++) {
    cpu_set_t s; CPU_ZERO(&s); CPU_SET(cpus[k], &s); sched_setaffinity(0, sizeof s, &s);
    uint64_t ctr; __asm__ volatile("mrs %0, CTR_EL0" : "=r"(ctr));
    printf("cpu%d CTR_EL0=%#lx ns/read: MIDR_EL1(trapped control)=%.1f CTR_EL0=%.1f CNTVCT_EL0=%.1f CNTFRQ_EL0=%.1f TPIDR_EL0(hw control)=%.1f\n",
      cpus[k], ctr, BENCH("MIDR_EL1"), BENCH("CTR_EL0"), BENCH("CNTVCT_EL0"), BENCH("CNTFRQ_EL0"), BENCH("TPIDR_EL0"));
  }
  return 0;
}
