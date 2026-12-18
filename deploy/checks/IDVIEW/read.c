// SPDX-License-Identifier: Apache-2.0
// D-IDVIEW. Only this short-lived child changes affinity.
#define _GNU_SOURCE
#include <inttypes.h>
#include <sched.h>
#include <stdio.h>
#include <stdlib.h>

static int pinned(int cpu) {
    cpu_set_t mask;
    return sched_getaffinity(0, sizeof mask, &mask) == 0 &&
           CPU_COUNT(&mask) == 1 && CPU_ISSET(cpu, &mask) && sched_getcpu() == cpu;
}

int main(int argc, char **argv) {
    if (argc != 2) return 1;
    char *end;
    long count = strtol(argv[1], &end, 10);
    if (*end || count <= 0 || count > CPU_SETSIZE) return 1;
    for (int cpu = 0; cpu < count; cpu++) {
        cpu_set_t mask;
        CPU_ZERO(&mask);
        CPU_SET(cpu, &mask);
        if (sched_setaffinity(0, sizeof mask, &mask) || !pinned(cpu)) {
            fprintf(stderr, "cannot pin CPU %d\n", cpu);
            return 1;
        }
        uint64_t ctr, dczid, cntfrq;
#ifdef OSW_PROFILE
#include "el0.inc"
#endif
        __asm__ volatile("mrs %0, ctr_el0\n\tmrs %1, dczid_el0\n\tmrs %2, cntfrq_el0"
                         : "=r"(ctr), "=r"(dczid), "=r"(cntfrq) : : "memory");
        if (!pinned(cpu)) return 1;
        printf("%d %" PRIu64 " %" PRIu64 " %" PRIu64 "\n", cpu, ctr, dczid, cntfrq);
    }
    return 0;
}
