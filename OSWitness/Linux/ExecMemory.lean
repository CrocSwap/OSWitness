/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.AuxvLaunch
/-!
# What Linux has put into memory when a static file starts

`linuxLaunch` fixes the registers after `execve` and says nothing about memory. This is a second record beside it; `linuxLaunch` stays as it is.
Contents always means: in memory, or kept by Linux until the first use (`space.content`). So the record is also right when no page is in memory yet.

FACTS ABOUT LINUX: `starts`, `count`, `vector`, `pages`, `stack`, `loaded`, `rights`, `filled`, `grows`, `tagless`, `growsTagless`, `noRseq`.
`argv` and `env` are what the program SEES. If the caller gives an empty `argv`, Linux puts in one empty text.
CONDITIONS ON THE FILE: `File.read` below: static, not moved, no interpreter, no executable stack. Every part can be read, a part that is longer in memory than in the
file can also be written, and the parts share no page, start at 4096 or above and end at or below 2^47. Of the program headers only PT_LOAD, PT_NULL, PT_NOTE, PT_PHDR, PT_TLS, PT_GNU_STACK and
PT_GNU_RELRO are allowed; so a file with PT_GNU_PROPERTY is not covered.
A file that asks for an executable stack is NOT covered: `linuxLaunch` says that the area into which the stack grows is read-write, and for such a file Linux makes it rwx.
NOT HERE: the program headers at AT_PHDR, the 16 bytes at AT_RANDOM, AT_SECURE, the vDSO, the heap, code pages marked for BTI. The start code of musl and of glibc needs some of them.
A page of the file that is not in memory yet is read from the disk later: the file must not change during the run.
Every field but `tagless`, `grows` and `growsTagless` was compared (26 December 2026) with the source of GB10's kernel, Ubuntu linux-nvidia-7.0 7.0.0-1019.19~24.04.2: fs/binfmt_elf.c `create_elf_tables`, `load_elf_binary`,
`elf_load`; fs/exec.c `setup_arg_pages`, `do_execveat_common`; `rseq_execve`. `tagless`, `growsTagless`: the processor ignores the top byte (TCR_EL1.TBI0, set in arch/arm64/mm/proc.S), and Linux does so when a page is missing (`untagged_addr` in arch/arm64/mm/fault.c). Not compared: the page fault code that reads an absent page later.
`grows` was compared with the same source on 29 December 2026, there with the page fault code, too: arch/arm64/mm/fault.c, mm/vma.c `expand_downwards`, mm/memory.c `do_anonymous_page`. Tried on GB10.
-/
@[expose] public noncomputable section
namespace OSWitness.Linux.Exec
open OSWitness.Machine OSWitness.Contract
open IsaWitness.Std (State)
set_option autoImplicit false

abbrev Bytes := VA → Option (BitVec 8)

/-- Eight bytes from `a` on, the lowest first. -/
def WordAt (M : Bytes) (a : VA) (w : BitVec 64) : Prop :=
  ∀ i < 8, M (a + BitVec.ofNat 64 i) = some (w.extractLsb' (8 * i) 8)

def WordsAt (M : Bytes) (a : VA) (ws : List (BitVec 64)) : Prop :=
  ∀ i (h : i < ws.length), WordAt M (a + BitVec.ofNat 64 (8 * i)) ws[i]

/-- A text: its bytes, none of them zero, then a zero. -/
def TextAt (M : Bytes) (a : VA) (t : List (BitVec 8)) : Prop :=
  (∀ b ∈ t, b ≠ 0#8) ∧ ∀ i (h : i < (t ++ [0#8]).length), M (a + BitVec.ofNat 64 i) = some (t ++ [0#8])[i]

/-- The words from SP upwards: `argc`, the pointers to the arguments, 0, the pointers to the environment, 0, the auxiliary vector. -/
def startWords (ps es : List (BitVec 64)) (auxv : List (Nat × BitVec 64)) : List (BitVec 64) :=
  [BitVec.ofNat 64 ps.length] ++ ps ++ [0#64] ++ es ++ [0#64] ++ auxv.flatMap fun p => [BitVec.ofNat 64 p.1, p.2]

/-- One loadable part of the file (PT_LOAD): `size` bytes in memory from `base` on. The file has the first ones, `data`; in a part that may be written the others are 0 (.bss). -/
structure Part where
  base : Nat
  size : Nat
  data : List (BitVec 8)
  perms : Perms
  deriving DecidableEq

def Part.byte (p : Part) (i : Nat) : BitVec 8 := p.data.getD i 0

/-- What Linux takes from a static ELF file. -/
structure File where
  entry : Nat
  parts : List Part
  deriving DecidableEq

/-! ### From the bytes of an ELF file -/
/-- The number in `n` bytes from `o` on, the lowest first. -/
def num (b : List (BitVec 8)) (o n : Nat) : Nat := (List.range n).foldr (fun i a => (b.getD (o + i) 0).toNat + 256 * a) 0

/-- One program header, at `h`: PT_LOAD gives a part, PT_NULL, PT_NOTE, PT_PHDR, PT_TLS, PT_GNU_RELRO and a PT_GNU_STACK without PF_X
give nothing, everything else is refused. Linux does nothing with PT_TLS and PT_GNU_RELRO here: thread-local storage and the later protection are the work of the program. -/
def readHeader (b : List (BitVec 8)) (h : Nat) : Option (List Part) :=
  let flags := num b (h + 4) 4
  let off := num b (h + 8) 8
  let base := num b (h + 16) 8
  let inFile := num b (h + 32) 8
  let size := num b (h + 40) 8
  match num b h 4 with
  | 0 | 4 | 6 | 7 | 0x6474e552 => some []
  | 0x6474e551 => if flags % 2 = 0 then some [] else none
  | 1 =>
    -- not on page 0: there Linux can put a page of zeros over the part after loading it (MMAP_PAGE_ZERO, fs/binfmt_elf.c load_elf_binary)
    -- only a part that may be read (flag 4); longer than in the file: only one that may be read and written (flags 4 and 2)
    if 0 < size ∧ flags / 4 % 2 = 1 ∧ (inFile = size ∨ inFile < size ∧ flags / 2 % 4 = 3) ∧ off + inFile ≤ b.length ∧ base % 4096 = off % 4096 ∧ 4096 ≤ base ∧ base + size ≤ 2 ^ 47 then
      some [⟨base, size, (b.drop off).take inFile, ⟨flags / 4 % 2 = 1, flags / 2 % 2 = 1, flags % 2 = 1⟩⟩]
    else none
  | _ => none

/-- The parts lie one above the other and share no page. -/
def apart : List Part → Bool
  | p :: q :: ps => decide ((p.base + p.size - 1) / 4096 < q.base / 4096) && apart (q :: ps)
  | _ => true

/-- A little-endian ELF64 file for AArch64 (183) that is not moved (ET_EXEC, 2). `none` means: not covered here. -/
def File.read (b : List (BitVec 8)) : Option File :=
  if num b 0 4 = 0x464c457f ∧ num b 4 2 = 0x102 ∧ num b 16 2 = 2 ∧ num b 18 2 = 183 ∧ num b 54 2 = 56 ∧
      num b 32 8 + 56 * num b 56 2 ≤ b.length then do
    let parts ← (List.range (num b 56 2)).mapM fun i => readHeader b (num b 32 8 + 56 * i)
    if apart parts.flatten then some ⟨num b 24 8, parts.flatten⟩ else none
  else none

/-- The address without its top byte. Linux ignores the top byte of a user address. -/
def plain (v : VA) : Nat := v.toNat % 2 ^ 56

/-- `v` lies on a page that this part touches. Linux maps whole pages. -/
def Part.Page (p : Part) (v : VA) : Prop := p.base / 4096 ≤ plain v / 4096 ∧ plain v / 4096 ≤ (p.base + p.size - 1) / 4096

/-- The stack: whole pages from `low` to `top`. -/
structure Stack where
  low : Nat
  top : Nat

def Stack.Has (t : Stack) (v : VA) : Prop := t.low ≤ plain v ∧ plain v < t.top

noncomputable abbrev contents (k : LinuxK) (s : State) : Bytes := space.content k (userSide s)

structure Memory (file : File) (area : Stack) (argv env : List (List (BitVec 8))) (tid : Nat) (k : LinuxK) (s : State) : Prop where
  /-- The first instruction is the one that the file names. `linuxLaunch` ties the PC only to AT_ENTRY, not to a file. -/
  starts : s.regs._PC = BitVec.ofNat 64 file.entry
  /-- `argc` as the program sees it is never 0 (see above) and fits into an `int`. -/
  count : 1 ≤ argv.length ∧ argv.length < 2 ^ 31
  /-- The words at SP, and the texts that they point to. All of it lies in the stack. -/
  vector : ∃ ps es : List (BitVec 64), ps.length = argv.length ∧ es.length = env.length ∧
    WordsAt (contents k s) s.regs.SP_EL0 (startWords ps es k.auxv) ∧
    area.low ≤ s.regs.SP_EL0.toNat ∧ s.regs.SP_EL0.toNat + 8 * (startWords ps es k.auxv).length ≤ area.top ∧
    (∀ x ∈ ps.zip argv, TextAt (contents k s) x.1 x.2 ∧ area.low ≤ x.1.toNat ∧ x.1.toNat + x.2.length < area.top) ∧
    (∀ x ∈ es.zip env, TextAt (contents k s) x.1 x.2 ∧ area.low ≤ x.1.toNat ∧ x.1.toNat + x.2.length < area.top)
  pages : area.low % 4096 = 0 ∧ area.top % 4096 = 0 ∧ area.top ≤ 2 ^ 48
  stack : ∀ v, area.Has v → k.regions v = some ⟨⟨true, true, false⟩, .anon⟩
  /-- The bytes of the file. Where the file has none: zeros, but only in a part that may be written. In another part Linux clears nothing, and the next bytes of
  the file stay there (tried on GB10). -/
  loaded : ∀ p ∈ file.parts, ∀ i < p.size, i < p.data.length ∨ p.perms.write = true → contents k s (BitVec.ofNat 64 (p.base + i)) = some (p.byte i)
  /-- Linux gives read and write to the whole pages behind the bytes of the file, whatever the file asks (`vm_brk_flags`). So a part that is longer than its bytes is
  covered only if it asks for both. -/
  rights : ∀ p ∈ file.parts, p.data.length = p.size ∨ (p.perms.read = true ∧ p.perms.write = true) → ∀ v, p.Page v → ∃ b, k.regions v = some ⟨p.perms, b⟩
  /-- Every byte of these pages has contents, also where this record does not say which. -/
  filled : ∀ v, (area.Has v ∨ ∃ p ∈ file.parts, p.Page v) → (contents k s v).isSome
  /-- The area into which the stack may grow. For every byte of it a content is fixed at the start: if the program gets to the byte before anybody has written there, it
  reads this content. This record does not say which. It does not say that the first use succeeds: Linux may send a signal instead.
  It is about the start: pages that join this area later, after a higher stack limit, are not meant. -/
  grows : ∀ v, k.stackReserve v → (contents k s v).isSome
  tagless : ∀ v w, (area.Has v ∨ ∃ p ∈ file.parts, p.Page v) → TagAlias v w → contents k s v = contents k s w
  /-- For the area into which the stack may grow, too, the top byte of an address makes no difference: an address with another top byte lies in this area as well, and it
  has the same content. -/
  growsTagless : ∀ v w, k.stackReserve v → TagAlias v w → k.stackReserve w ∧ contents k s v = contents k s w
  noRseq : k.rseqReg tid = none

/-- A start of the program: registers and kernel record from `linuxLaunch`, memory from here. -/
def Started (file : File) (area : Stack) (argv env : List (List (BitVec 8))) (tid : Nat) (k : LinuxK) (s : State) : Prop :=
  linuxLaunch.init s k tid ∧ Memory file area argv env tid k s

/-- The word at SP is the number of arguments. -/
theorem Memory.argc {file : File} {area : Stack} {argv env : List (List (BitVec 8))} {tid : Nat} {k : LinuxK} {s : State}
    (h : Memory file area argv env tid k s) : WordAt (contents k s) s.regs.SP_EL0 (BitVec.ofNat 64 argv.length) := by
  obtain ⟨ps, es, n, _, words, _⟩ := h.vector
  have := words 0 (by simp [startWords])
  simpa [startWords, n] using this

end OSWitness.Linux.Exec
end
