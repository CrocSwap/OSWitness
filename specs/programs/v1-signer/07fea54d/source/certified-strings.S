.text
.p2align 2
.global __wrap_memcpy
.hidden __wrap_memcpy
.type __wrap_memcpy, %function
__wrap_memcpy:
.incbin "memcpy.bin"
.size __wrap_memcpy, .-__wrap_memcpy
.p2align 2
.global __wrap_memset
.hidden __wrap_memset
.type __wrap_memset, %function
__wrap_memset:
.incbin "memset.bin"
.size __wrap_memset, .-__wrap_memset
.p2align 2
.global __wrap_memmove
.hidden __wrap_memmove
.type __wrap_memmove, %function
__wrap_memmove:
.incbin "memmove.bin"
.size __wrap_memmove, .-__wrap_memmove
.p2align 2
.section .note.GNU-stack,"",%progbits
