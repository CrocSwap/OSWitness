/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.TlbMaintenance

public section
namespace OSWitness.Deploy.TlbMaintenance
set_option autoImplicit false

theorem sat (n page : Nat) (b : UInt8) :
    let a : Use Nat := ⟨n, page, some page, none⟩
    let r : Retirement Nat := ⟨page, n+1, some (n+3), [b], [b], false, false, false, []⟩
    let u : Use Nat := ⟨n+2, page, none, some r⟩
    let z : Use Nat := ⟨n+4, page+1, some (page+1), none⟩
    Holds ⟨⟨[a], []⟩, [⟨[u], []⟩], ⟨[z], []⟩⟩ := by
  simp [Holds, HostInterval.Throughout, Allowed, Retirement.StoresOK, Retirement.pageAt, applied]

theorem fal (n page : Nat) (b : UInt8) :
    let a : Use Nat := ⟨n, page, some page, none⟩
    let r : Retirement Nat := ⟨page, n+1, some (n+2), [b], [b], false, false, false, []⟩
    let u : Use Nat := ⟨n+3, page, none, some r⟩
    let z : Use Nat := ⟨n+4, page+1, some (page+1), none⟩
    ¬ Holds ⟨⟨[a], []⟩, [⟨[u], []⟩], ⟨[z], []⟩⟩ := by
  simp [Holds, HostInterval.Throughout, Allowed, Retirement.StoresOK, Retirement.pageAt, applied]

theorem changedBytes (n page : Nat) (b c : UInt8) (diff : c ≠ b) :
    let r : Retirement Nat := ⟨page, n, none, [b], [c], false, false, false, []⟩
    ¬ Allowed ⟨n+1, page, none, some r⟩ := by
  simp [Allowed, Retirement.StoresOK, Retirement.pageAt, applied, diff]

theorem remap (n : Nat) (b c : UInt8) :
    let r : Retirement Bool := ⟨false, n, none, [b], [b], false, false, false, []⟩
    let u : Use Bool := ⟨n+1, false, some true, some r⟩
    Allowed u ∧ (SameRead u (fun page => some [if page then c else b]) ↔ c = b) := by
  simp [SameRead, Allowed, Retirement.StoresOK, Retirement.pageAt, applied]

/-! ## Facts -/

/-- Without own stores the condition is the signed one. -/
theorem allowed_without_stores {T : Type} (u : Use T)
    (none : ∀ r, u.retirement = some r → r.stores = []) :
    Allowed u ↔ (u.current = some u.used ∨
      ∃ r, u.retirement = some r ∧ u.used = r.old ∧ r.changedAt < u.time ∧
        (∀ t, r.completedAt = some t → u.time < t) ∧
        r.freed = false ∧ r.copiedFrom = false ∧ r.reused = false ∧
        r.originalPage ≠ [] ∧ r.pageAtUse = r.originalPage) := by
  constructor <;> rintro (h | ⟨r, eq, rest⟩)
  · exact .inl h
  · exact .inr ⟨r, eq, by simpa [Retirement.StoresOK, Retirement.pageAt, applied, none r eq] using rest⟩
  · exact .inl h
  · exact .inr ⟨r, eq, by simpa [Retirement.StoresOK, Retirement.pageAt, applied, none r eq] using rest⟩

/-- A copy that keeps the stores holds the original page with every own store applied. -/
theorem copy_has_all {T : Type} {r : Retirement T} {c : Copy} (h : CopyKeeps r c) :
    c.bytes = applied r.originalPage r.stores := by
  rw [h.2.2, Retirement.pageAt, List.filter_eq_self.mpr fun s m => decide_eq_true (h.2.1 s m)]

/-- Migration, KSM, collapse, swap-out: the flush is complete before the copy, and a store through the
old translation is over before the flush is complete (`StoresOK`). -/
theorem keeps_of_flush {T : Type} {r : Retirement T} {c : Copy} {done : Nat}
    (ok : r.StoresOK) (complete : r.completedAt = some done) (order : done ≤ c.time)
    (bytes : c.bytes = r.pageAt c.time) : CopyKeeps r c :=
  ⟨ok, fun s m => Nat.lt_of_lt_of_le ((ok.2 s m).2.1 done complete) order, bytes⟩

/-- No store through the old translation succeeds, so the copy may come before the flush.
Copy-on-write: the old translation is read-only. Swap-out with a clean entry: the entry is cleared,
so a store faults. -/
theorem keeps_of_quiet {T : Type} {r : Retirement T} {c : Copy}
    (quiet : r.stores = []) (bytes : c.bytes = r.originalPage) : CopyKeeps r c := by
  simp [CopyKeeps, Retirement.StoresOK, Retirement.pageAt, applied, quiet, bytes]

/-! ## Controls -/

/-- A store at time 2 and a later read through the old translation pass, before the flush is complete. -/
theorem sat_store (page : Nat) (a b : UInt8) :
    let r (now : List UInt8) : Retirement Nat := ⟨page, 1, some 4, [a], now, false, false, false, [⟨2, 0, b⟩]⟩
    Allowed ⟨2, page, none, some (r [a])⟩ ∧ Allowed ⟨3, page, none, some (r [b])⟩ ∧
      CopyKeeps (r [b]) ⟨4, [b]⟩ := by
  simp [Allowed, CopyKeeps, Retirement.StoresOK, Retirement.pageAt, applied]

/-- A store outside the page is rejected, it would otherwise vanish without a trace. -/
theorem outside_store (page : Nat) (a b : UInt8) :
    let r : Retirement Nat := ⟨page, 1, some 4, [a], [a], false, false, false, [⟨2, 1, b⟩]⟩
    ¬ Allowed ⟨3, page, none, some r⟩ := by
  simp [Allowed, Retirement.StoresOK]

/-- A change that is not the program's own is still rejected. -/
theorem foreign_change (n page : Nat) (b c : UInt8) (diff : c ≠ b) :
    let r : Retirement Nat := ⟨page, n, none, [b], [c], false, false, false, []⟩
    ¬ Allowed ⟨n+1, page, none, some r⟩ := by
  simp [Allowed, Retirement.pageAt, applied, diff]

/-- Two stores listed in the wrong order are rejected. -/
theorem unordered (page : Nat) (a b c : UInt8) (now : List UInt8) :
    let r : Retirement Nat := ⟨page, 1, some 9, [a], now, false, false, false, [⟨3, 0, b⟩, ⟨2, 0, c⟩]⟩
    ¬ Allowed ⟨4, page, none, some r⟩ := by
  simp [Allowed, Retirement.StoresOK]

/-- R1's case: written 2 at time 2 and 3 at time 3, listed the other way round. The page holding 2 is
rejected, also as a copy. -/
theorem unordered_r1 :
    let r : Retirement Nat := ⟨7, 1, some 9, [1], [2], false, false, false, [⟨3, 0, 3⟩, ⟨2, 0, 2⟩]⟩
    ¬ Allowed ⟨5, 7, none, some r⟩ ∧ ¬ CopyKeeps r ⟨9, [2]⟩ := by
  simp [Allowed, CopyKeeps, Retirement.StoresOK]

/-- A store listed after the flush is complete is rejected, also at an earlier use. -/
theorem listed_late (page : Nat) (a b : UInt8) (now : List UInt8) :
    let r : Retirement Nat := ⟨page, 1, some 4, [a], now, false, false, false, [⟨5, 0, b⟩]⟩
    ¬ Allowed ⟨3, page, none, some r⟩ := by
  simp [Allowed, Retirement.StoresOK]

/-- The whole condition holds for a run with a store in the window and a copy after it, and fails if
the copy misses the store. -/
theorem holds_iff_copy (page : Nat) (a b c : UInt8) :
    let r (now : UInt8) : Retirement Nat := ⟨page, 1, some 4, [a], [now], false, false, false, [⟨2, 0, b⟩]⟩
    let first : Point Nat := ⟨[⟨0, page, some page, none⟩], []⟩
    let window : Point Nat := ⟨[⟨2, page, none, some (r a)⟩, ⟨3, page, none, some (r b)⟩], [(r b, ⟨4, [c]⟩)]⟩
    let last : Point Nat := ⟨[⟨5, page+1, some (page+1), none⟩], []⟩
    Holds ⟨first, [window], last⟩ ↔ c = b := by
  simp [Holds, HostInterval.Throughout, Allowed, CopyKeeps, Retirement.StoresOK, Retirement.pageAt, applied]

/-- A copy taken before a store is rejected: this is the lost store. -/
theorem lost_store (page : Nat) (a b : UInt8) (bytes : List UInt8) :
    let r : Retirement Nat := ⟨page, 1, some 4, [a], [a], false, false, false, [⟨3, 0, b⟩]⟩
    ¬ CopyKeeps r ⟨2, bytes⟩ := by
  simp [CopyKeeps]

/-- A store after the flush is complete is rejected. -/
theorem late_store (page : Nat) (a : UInt8) :
    let r : Retirement Nat := ⟨page, 1, some 2, [a], [a], false, false, false, []⟩
    ¬ Allowed ⟨3, page, none, some r⟩ := by
  simp [Allowed]

end OSWitness.Deploy.TlbMaintenance
end
