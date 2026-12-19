/- SPDX-License-Identifier: Apache-2.0 -/
module

@[expose] public section
namespace OSWitness.Deploy.VdsoRun
set_option autoImplicit false

/-- Byte ranges from all matching mapping lines, before any count or
length check. The optional digest is for the bytes actually read from
the checker process. Failure to obtain a sample is represented by none. -/
structure ImageSample where
  ranges : List (Nat × Nat)
  digest : Option String

/-- The checker allows relocation between observations. It checks exactly
one matching mapping and the digest of the bytes read at its own address.
Digest computation and attribution to those bytes remain external. -/
def imageCheck (size : Nat) (pin : String) : Option ImageSample → Bool
  | some ⟨[(lo, hi)], some digest⟩ => hi == lo + size && digest == pin
  | _ => false

def imageSamples (size : Nat) (pin : String) (pre finish : Option ImageSample) : Bool :=
  imageCheck size pin pre && imageCheck size pin finish

end OSWitness.Deploy.VdsoRun
end
