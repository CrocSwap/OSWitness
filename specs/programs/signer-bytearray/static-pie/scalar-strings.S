.text
.p2align 2
.global __wrap_strlen
.global __wrap___strlen
.hidden __wrap_strlen
.hidden __wrap___strlen
.type __wrap_strlen, %function
.type __wrap___strlen, %function
__wrap_strlen:
__wrap___strlen:
    mov x1, x0
.Lstrlen_read:
    ldrb w4, [x1], #1
    cbnz x4, .Lstrlen_read
    sub x0, x1, x0
    sub x0, x0, #1
    ret
.size __wrap_strlen, .-__wrap_strlen
.size __wrap___strlen, .-__wrap___strlen

.p2align 2
.global __wrap_memchr
.global __wrap___memchr
.hidden __wrap_memchr
.hidden __wrap___memchr
.type __wrap_memchr, %function
.type __wrap___memchr, %function
__wrap_memchr:
__wrap___memchr:
    cbz x2, .Lmemchr_miss
    and x3, x1, #0xff
    mov x1, x0
.Lmemchr_read:
    ldrb w4, [x1], #1
    sub x4, x4, x3
    cbz x4, .Lmemchr_hit
    sub x2, x2, #1
    cbnz x2, .Lmemchr_read
.Lmemchr_miss:
    mov x0, xzr
    ret
.Lmemchr_hit:
    sub x0, x1, #1
    ret
.size __wrap_memchr, .-__wrap_memchr
.size __wrap___memchr, .-__wrap___memchr

.section .note.GNU-stack,"",%progbits
