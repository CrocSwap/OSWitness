/* The C allocation ABI uses the mimalloc instance in Lean's runtime. */
.text
.p2align 2

.macro forward public, target
.global \public
.type \public, %function
\public:
    b \target
.size \public, . - \public
.endm

forward malloc, mi_malloc
forward free, mi_free
forward calloc, mi_calloc
forward realloc, mi_realloc
forward aligned_alloc, mi_aligned_alloc
forward memalign, mi_memalign
forward posix_memalign, mi_posix_memalign
forward valloc, mi_valloc
forward pvalloc, mi_pvalloc
forward malloc_usable_size, mi_usable_size

.section .note.GNU-stack,"",%progbits
