/* m8-uapi (runtime-arch, D1589): sizes of the kernel uapi structs (kernel headers only, no glibc types). */
#include <stdio.h>
#include <linux/time_types.h>
#include <linux/utsname.h>
#include <linux/resource.h>
#include <linux/sysinfo.h>
int main(void) {
  printf("uapi: __kernel_timespec=%zu new_utsname=%zu rusage=%zu sysinfo=%zu rlimit64=%zu unsigned=%zu\n",
         sizeof(struct __kernel_timespec), sizeof(struct new_utsname), sizeof(struct rusage), sizeof(struct sysinfo), sizeof(struct rlimit64), sizeof(unsigned));
  return 0;
}
