# m10-setvma: signer-872a __set_vma_name gate (static disassembly, GB10)

Binary: /home/doug/fleet/sprint/burn-4-scratch/modelat-capture-782b/signer-872a.elf
sha256: 872a9eb97405f71839b60d9a3b239fc0da5781fde2816ed390f3442c463b3d3e
glibc: GNU C Library (Ubuntu GLIBC 2.39-0ubuntu8.9) stable release version 2.39.

## __set_vma_name (objdump -d)
```
000000000040cd20 <__set_vma_name>:
  40cd20:	sub	sp, sp, #0x40
  40cd24:	adrp	x5, 462000 <tunable_list+0x558>
  40cd28:	ldr	x5, [x5, #3272]
  40cd2c:	stp	x29, x30, [sp, #16]
  40cd30:	add	x29, sp, #0x10
  40cd34:	stp	x21, x22, [sp, #48]
  40cd38:	mov	x21, x0
  40cd3c:	adrp	x22, 47c000 <_ZL10mi_options+0x1c8>
  40cd40:	ldr	x0, [x5]
  40cd44:	str	x0, [sp, #8]
  40cd48:	mov	x0, #0x0                   	// #0
  40cd4c:	add	x0, x22, #0xe6c
  40cd50:	ldr	w0, [x0]
  40cd54:	cbnz	w0, 40cd84 <__set_vma_name+0x64>
  40cd58:	adrp	x0, 462000 <tunable_list+0x558>
  40cd5c:	ldr	x0, [x0, #3272]
  40cd60:	ldr	x2, [sp, #8]
  40cd64:	ldr	x1, [x0]
  40cd68:	subs	x2, x2, x1
  40cd6c:	mov	x1, #0x0                   	// #0
  40cd70:	b.ne	40cde8 <__set_vma_name+0xc8>  // b.any
  40cd74:	ldp	x29, x30, [sp, #16]
  40cd78:	ldp	x21, x22, [sp, #48]
  40cd7c:	add	sp, sp, #0x40
  40cd80:	ret
  40cd84:	mov	w0, #0x1c                  	// #28
  40cd88:	stp	x19, x20, [sp, #32]
  40cd8c:	mov	x20, x1
  40cd90:	mov	x19, x2
  40cd94:	add	x1, sp, #0x4
  40cd98:	mov	x2, #0x0                   	// #0
  40cd9c:	bl	42eb14 <__tunable_get_val>
  40cda0:	ldr	w0, [sp, #4]
  40cda4:	cbz	w0, 40cdd8 <__set_vma_name+0xb8>
  40cda8:	mov	x0, #0x4d41                	// #19777
  40cdac:	mov	x2, x21
  40cdb0:	mov	x3, x20
  40cdb4:	mov	x4, x19
  40cdb8:	movk	x0, #0x5356, lsl #16
  40cdbc:	mov	x1, #0x0                   	// #0
  40cdc0:	mov	x8, #0xa7                  	// #167
  40cdc4:	svc	#0x0
  40cdc8:	cmn	w0, #0x16
  40cdcc:	b.eq	40cdd8 <__set_vma_name+0xb8>  // b.none
  40cdd0:	ldp	x19, x20, [sp, #32]
  40cdd4:	b	40cd58 <__set_vma_name+0x38>
  40cdd8:	add	x22, x22, #0xe6c
  40cddc:	str	wzr, [x22]
  40cde0:	ldp	x19, x20, [sp, #32]
  40cde4:	b	40cd58 <__set_vma_name+0x38>
  40cde8:	stp	x19, x20, [sp, #32]
  40cdec:	bl	40e790 <__stack_chk_fail>
```

## tunable_list[28] (vaddr 0x461aa8 + 28*128; 128-byte entries, 32 entries)
name glibc.mem.decorate_maps; type_code 0 (INT_32) at +48, min 0 at +56, max 1 at +64, def 0 at +72, val 0 at +80.

## Env aliases (added after Deploy 6bbc22f)
Each tunable entry has an env alias at offset +105. Nine entries carry one, for example 2 glibc.malloc.trim_threshold MALLOC_TRIM_THRESHOLD_, 16 glibc.cpu.hwcap_mask LD_HWCAP_MASK, and 31 glibc.malloc.check MALLOC_CHECK_.
Entry 28 glibc.mem.decorate_maps has no alias, so GLIBC_TUNABLES is its only setter. Deploy/V1.lean v1_no_glibc_tunables (no env entry starts with "GLIBC_TUNABLES=") therefore keeps it at 0.
signerSha256 in Deploy/V1.lean equals this binary: 872a9eb97405f71839b60d9a3b239fc0da5781fde2816ed390f3442c463b3d3e.
