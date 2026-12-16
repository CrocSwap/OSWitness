import Secp256k1.Group
import Secp256k1.Scalar
import Secp256k1.Bytes

/-! Representation tests used by the FR0 fast checks (Schnorr/ECDSA/Recovery/MuSig).

Every field element and scalar this library constructs is canonical (limbs in range, value below the modulus).
The fast checks test that invariant at run time on the values they reason about; when a test fails they fall back
to the standard verifier, so the soundness proofs (Secp256k1Proofs.FR0Fast) need no global invariant. -/

namespace Secp256k1

/-- PUBLIC inputs only: true iff the radix-2^26 limbs are in range (top limb 22 bits) and the value is below
    p = 2^256 - 2^32 - 977. With in-range limbs the value reaches p only if limbs 2..9 are all ones and the low two
    limbs (as a 52-bit number) are at least p mod 2^52 = 4503595332402223. -/
def FE.isCanonical (a : FE) : Bool :=
  a.l0.toNat < 67108864 && a.l1.toNat < 67108864 && a.l2.toNat < 67108864 && a.l3.toNat < 67108864 &&
  a.l4.toNat < 67108864 && a.l5.toNat < 67108864 && a.l6.toNat < 67108864 && a.l7.toNat < 67108864 &&
  a.l8.toNat < 67108864 && a.l9.toNat < 4194304 &&
  !(a.l9.toNat == 4194303 && a.l8.toNat == 67108863 && a.l7.toNat == 67108863 && a.l6.toNat == 67108863 &&
    a.l5.toNat == 67108863 && a.l4.toNat == 67108863 && a.l3.toNat == 67108863 && a.l2.toNat == 67108863 &&
    decide (4503595332402223 ≤ a.l1.toNat * 67108864 + a.l0.toNat))

/-- PUBLIC inputs only: all three Jacobian coordinates canonical. -/
def Jacobian.isCanonical (a : Jacobian) : Bool :=
  a.x.isCanonical && a.y.isCanonical && a.z.isCanonical

/-- True iff the eight Montgomery limbs are below 2^32 and their value is below n. Fixed-width word arithmetic
    (the packed comparison is the constant-time `Words.lessThanBit`); safe on a secret scalar. -/
def Scalar.isCanonical (a : Scalar) : Bool :=
  a.l0 < 4294967296 && a.l1 < 4294967296 && a.l2 < 4294967296 && a.l3 < 4294967296 &&
  a.l4 < 4294967296 && a.l5 < 4294967296 && a.l6 < 4294967296 && a.l7 < 4294967296 &&
  (Words.mk (a.l0 + (a.l1 <<< (32 : UInt64))) (a.l2 + (a.l3 <<< (32 : UInt64)))
    (a.l4 + (a.l5 <<< (32 : UInt64))) (a.l6 + (a.l7 <<< (32 : UInt64)))).lessThanBit Words.scalarModulus == 1

end Secp256k1
