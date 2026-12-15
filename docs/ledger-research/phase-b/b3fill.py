"""Ledger lane (runtime-arch, D1589): fill the B3 rows in OSWitness/Linux/Ledger/faults.tsv against the landed clause
(main, Faults.lean after ce4328a). B3's own citations were line-checked and are kept. Verdicts stay pending (burn-3)."""
import sys
V = "[src 7.0.0-1019.19~24.04.2]"; E = "arch/arm64/kernel/entry-common.c"; T = "arch/arm64/kernel/traps.c"; FT = "arch/arm64/mm/fault.c"
M6 = ("GB10 reachability (measure/m6.out, all 20 CPUs, EL0 MRS of the sanitized ID registers): ID_AA64ISAR2_EL1.APA3 = 5 (FEAT_FPAC, so EC 0x1C is reachable: "
      "AT_HWCAP has PACA); ISAR2.MOPS = 0 and HWCAP2_MOPS = 0 (EC 0x27 unreachable); PFR1.GCS = 0 (EC 0x2D unreachable); PFR1.BT = 1 and HWCAP2_BTI (EC 0x0D reachable on "
      "guarded pages); PFR1.MTE = 1 (instructions only) and HWCAP2_MTE = 0 (no tag-check faults).")
M7 = ("measure/m7.out (cores 0/A725 and 5/X925): CTR_EL0 0.3-0.4 ns and CNTFRQ_EL0 0.3-0.6 ns per EL0 read against 67-91 ns for the trapped MIDR_EL1 control, so neither traps "
      "on GB10 (the ctr_read/cntfrq hooks are unreachable). CNTVCT_EL0 at 13-19 ns is below the trap cost, so not trapped (inferred). Source: INIT_SCTLR_EL1_MMU_ON sets UCT, UCI, "
      "nTWE and nTWI (arch/arm64/include/asm/sysreg.h:863-868).")
rows = {
 "syncECs": ("source",
   V + " " + E + ":752 el0t_64_sync_handler: the cases at :757-813 are SVC64 0x15, DABT_LOW 0x24, IABT_LOW 0x20, FP_ASIMD 0x07, SVE 0x19, SME 0x1D, FP_EXC64 0x2C, "
   "SYS64 0x18 and WFx 0x01 (:778-779), SP_ALIGN 0x26, PC_ALIGN 0x22, UNKNOWN 0x00, BTI 0x0D, MOPS 0x27, GCS 0x2D, BREAKPT_LOW 0x30, SOFTSTP_LOW 0x32, WATCHPT_LOW 0x34, BRK64 0x3C, "
   "FPAC 0x1C (EC values in arch/arm64/include/asm/esr.h:13-69); the default (:815-816) is el0_inv. The clause lists every case except WFx, which is never trapped: " + M7 + " " + M6,
   "The list equals the kernel switch minus WFx, and WFx cannot occur (SCTLR nTWE/nTWI, source). Checked line by line.", "accept"),
 "ecSignal": ("source",
   V + " SIGILL: 0x00 " + E + ":638-642 -> " + T + ":455/:473 do_el0_undef (ILL_ILLOPC); 0x0D :646-650 -> " + T + ":490-492 do_el0_bti; 0x1C :744-748 -> " + T + ":514-516 "
   "do_el0_fpac (ILL_ILLOPN). SIGSEGV: 0x2D :662-666 -> " + T + ":504-506 do_el0_gcs (SEGV_CPERR). SIGBUS: 0x22 :617-626 el0_pc and 0x26 :630-634 el0_sp -> " + FT + ":948-950 "
   "do_sp_pc_abort (BUS_ADRALN). SIGFPE: 0x2C :601 -> arch/arm64/kernel/fpsimd.c:1436 do_fpsimd_exc. SIGTRAP: 0x30 :678-685 do_breakpoint, 0x32 :691 el0_softstp, 0x34 :712-719 "
   "do_watchpoint, 0x3C :725-729 do_el0_brk64. " + M6,
   "Each EC maps to the kernel's signal. 0x2D cannot occur on GB10, and the debug ECs need a debugger or perf to arm them (unreachable in a v1 run; inferred).", "accept"),
 "accessTrapEC": ("source",
   V + " 0x07 " + E + ":577 -> arch/arm64/kernel/fpsimd.c:1418 do_fpsimd_acc; 0x19 :585 -> fpsimd.c:1330 do_sve_acc (enables SVE for the task and returns); 0x1D :593 -> "
   "fpsimd.c:1372 do_sme_acc. The SIGILL branches (fpsimd.c:1334, :1376/:1385, :1422) fire only when the unit is unsupported. GB10 has FP/SIMD, SVE and SVE2 and no SME "
   "(/proc/cpuinfo Features), so 0x07 and 0x19 always resolve, and 0x1D cannot arise (SME instructions are UNDEFINED and take EC 0x00; inferred).",
   "On GB10 the access traps enable the unit and resume with the user side unchanged.", "accept"),
 "classifyWith": ("source",
   V + " Aborts (0x20/0x24): " + E + ":549/:559 -> " + FT + ":928 do_mem_abort (table :866-) -> :556 do_page_fault. Not allowed: SIGSEGV (:776; si_code :681/:724 MAPERR, "
   ":636/:643/:688 ACCERR). Allowed: resolved, or SIGBUS (:745-750 VM_FAULT_SIGBUS BUS_ADRERR, :758 BUS_MCEERR_AR, :878 do_sea BUS_OBJERR, :895 BUS_ADRALN). SEGV_PKUERR (:652/:696) "
   "needs POE, which GB10 lacks (inferred); MTE tag faults are impossible (m6). EC 0x18: :609-613 -> " + T + ":814 do_el0_sys runs sys64_hooks (" + T + ":666-706), "
   "otherwise SIGILL (:652). MRS emulation: arch/arm64/kernel/cpufeature.c:4153 -> :4140 -> :4098 emulate_id_reg. " + M7 + " Other ECs: el0_inv -> " + T + ":889-896 "
   "bad_el0_sync (SIGILL); asynchronous entries (" + E + ":842 irq, :852 fiq, :871 error) are silent, hence the clause's 'SIGILL or silent'. MOPS (0x27) has no class: "
   "unreachable on GB10 (m6).",
   "The abort split and the 0x18 split match the kernel. On GB10 the only live 0x18 hook is MRS emulation: measured, which supports the B6 deployment statement the docstring "
   "defers. The disjunction for ECs outside syncECs is the honest bound, given that Entry has no sync/async marker.", "accept"),
}
p = "OSWitness/Linux/Ledger/faults.tsv"
L = open(p).read().splitlines(); hdr = L[0]; n = 0
for i, l in enumerate(L[1:], 1):
    c = l.split("\t"); k = c[0].split(".")[-1]
    if k in rows:
        ev, mech, just, prop = rows[k]
        c[2], c[3], c[4], c[5], c[6] = mech, ev, "pending", just + " (runtime-arch fill; B3 citations kept and line-checked)", prop
        L[i] = "\t".join(c); n += 1
    elif k.startswith("SIG"):
        c[3] = "source"; L[i] = "\t".join(c)
open(p, "w").write("\n".join(L) + "\n"); print("filled", n)
