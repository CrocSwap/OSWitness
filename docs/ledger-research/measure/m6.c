/* m6 (runtime-arch, D1589 B3 prep): EL0-visible (sanitized, kernel-emulated MRS) feature fields that decide
   whether the EL0 sync ECs FPAC (0x1C), MOPS (0x27), GCS (0x2D), BTI (0x0D), MTE tag faults can occur on GB10.
   Run pinned to every CPU. */
#define _GNU_SOURCE
#include <stdio.h>
#include <sched.h>
#include <stdint.h>
#include <sys/auxv.h>
#define R(name) ({ uint64_t v; __asm__ volatile("mrs %0, " name : "=r"(v)); v; })
int main(void){
  for (int c = 0; c < 20; c++) {
    cpu_set_t s; CPU_ZERO(&s); CPU_SET(c, &s); if (sched_setaffinity(0, sizeof s, &s)) continue;
    uint64_t isar1 = R("ID_AA64ISAR1_EL1"), isar2 = R("S3_0_C0_C6_2"), pfr1 = R("ID_AA64PFR1_EL1"), midr = R("MIDR_EL1");
    printf("cpu%02d midr=%#lx isar1=%#lx isar2=%#lx pfr1=%#lx | APA=%lu API=%lu APA3=%lu MOPS=%lu BT=%lu MTE=%lu GCS=%lu\n", c,
      midr, isar1, isar2, pfr1, (isar1>>4)&15, (isar1>>8)&15, (isar2>>12)&15, (isar2>>16)&15, pfr1&15, (pfr1>>8)&15, (pfr1>>44)&15);
  }
  unsigned long h2 = getauxval(AT_HWCAP2), h = getauxval(AT_HWCAP);
  printf("AT_HWCAP=%#lx AT_HWCAP2=%#lx HWCAP_PACA=%lu HWCAP2_BTI=%lu HWCAP2_MTE=%lu HWCAP2_MOPS=%lu\n", h, h2,
         (h>>30)&1, (h2>>17)&1, (h2>>18)&1, (h2>>43)&1);
  return 0;
}
