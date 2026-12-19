/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.SecretLifetime

public section
namespace OSWitness.Standard
open OSWitness.Linux (pageSize)
set_option autoImplicit false
variable {h : SecretLifetime} {ranges : List DeclaredRange} {page t u : Nat}

theorem declared_of_byte {r : DeclaredRange} {addr : Nat} (mem : r ∈ ranges)
    (lo : r.lo ≤ addr) (hi : addr < r.hi) : DeclaredPage ranges (addr / pageSize) :=
  ⟨r, mem, Nat.div_le_div_right lo, Nat.div_le_div_right (by omega)⟩

theorem SecretLifetime.Safe.has_page (ok : h.Safe ranges) :
    ∃ p, DeclaredPage ranges p ∧ h.Protected p := by
  obtain ⟨r, mem⟩ := List.exists_mem_of_ne_nil ranges ok.1
  have hit := declared_of_byte mem (Nat.le_refl r.lo) (ok.2.1 r mem).1
  exact ⟨_, hit, ok.2.2.2.2 _ hit⟩

theorem SecretLifetime.Safe.resident (ok : h.Safe ranges)
    (hit : DeclaredPage ranges page) (after : h.firstInput ≤ u) (last : u ≤ h.finish) :
    h.locked u page ∧ ∃ frame, h.backing u page = some frame := by
  obtain ⟨_, before, _, held⟩ := (ok.2.2.2.2 page hit).1
  exact held u (Nat.le_trans (Nat.le_of_lt before) after) last

/-- Use the backing at the later write event, even across migration. -/
theorem SecretLifetime.Safe.after_occupancy (ok : h.Safe ranges)
    (hit : DeclaredPage ranges page) (used : h.occupied t page)
    (later : t ≤ u) (last : u ≤ h.finish) :
    h.locked u page ∧ ∃ frame, h.backing u page = some frame ∧ ¬ h.persisted u frame := by
  have prior := (ok.2.2.2.2 page hit).2 t (Nat.le_trans later last) used
  obtain ⟨held, frame, atFrame⟩ := ok.resident hit (Nat.le_trans prior.1 later) last
  exact ⟨held, frame, atFrame, prior.2 u later last frame atFrame⟩

end OSWitness.Standard
end
