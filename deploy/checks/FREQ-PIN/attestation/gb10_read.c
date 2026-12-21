// SPDX-License-Identifier: GPL-2.0
// GB10 only. Cortex-X925 TRM A.1.16 and Cortex-A725 TRM A.1.17.
// EL2 must permit this MRS. Only X925 erratum 3692980 defines bit 41 here.
#include <linux/cpu.h>
#include <linux/module.h>
#include <linux/smp.h>
#include <asm/sysreg.h>

static unsigned long tag;
module_param(tag, ulong, 0);

static void sample(void *unused)
{
	u64 midr = read_sysreg(midr_el1);
	u64 value;

	if (midr != 0x410fd851 && midr != 0x410fd871)
		return;
	asm volatile("mrs %0, S3_0_C15_C8_1" : "=r" (value));
	pr_info("gb10_read tag=%lu cpu=%u midr=%08llx bit41=%u\n",
		tag, smp_processor_id(), midr, (unsigned int)((value >> 41) & 1));
}

static int __init gb10_start(void)
{
	cpus_read_lock();
	on_each_cpu(sample, NULL, 1);
	cpus_read_unlock();
	return 0;
}

static void __exit gb10_stop(void) {}
module_init(gb10_start);
module_exit(gb10_stop);
MODULE_LICENSE("GPL");
MODULE_DESCRIPTION("Read GB10 MIDR and CPUACTLR6 bit 41 on each online CPU");
