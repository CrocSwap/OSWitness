import Secp256k1.Field

namespace Secp256k1

namespace Bytes

/-- Offsets and lengths at this boundary are public. Callers check sizes. -/
@[inline] def readBE64 (data : ByteArray) (offset : Nat) : UInt64 :=
  (data[offset]!.toUInt64 <<< (56 : UInt64)) |||
  (data[offset+1]!.toUInt64 <<< (48 : UInt64)) |||
  (data[offset+2]!.toUInt64 <<< (40 : UInt64)) |||
  (data[offset+3]!.toUInt64 <<< (32 : UInt64)) |||
  (data[offset+4]!.toUInt64 <<< (24 : UInt64)) |||
  (data[offset+5]!.toUInt64 <<< (16 : UInt64)) |||
  (data[offset+6]!.toUInt64 <<< (8 : UInt64)) ||| data[offset+7]!.toUInt64

@[inline] def readBE32 (data : ByteArray) (offset : Nat) : UInt32 :=
  (data[offset]!.toUInt32 <<< (24 : UInt32)) |||
  (data[offset+1]!.toUInt32 <<< (16 : UInt32)) |||
  (data[offset+2]!.toUInt32 <<< (8 : UInt32)) ||| data[offset+3]!.toUInt32

@[inline] def pushBE64 (data : ByteArray) (x : UInt64) : ByteArray :=
  data.push (x >>> (56 : UInt64)).toUInt8 |>.push (x >>> (48 : UInt64)).toUInt8
    |>.push (x >>> (40 : UInt64)).toUInt8 |>.push (x >>> (32 : UInt64)).toUInt8
    |>.push (x >>> (24 : UInt64)).toUInt8 |>.push (x >>> (16 : UInt64)).toUInt8
    |>.push (x >>> (8 : UInt64)).toUInt8 |>.push x.toUInt8

@[inline] def pushBE32 (data : ByteArray) (x : UInt32) : ByteArray :=
  data.push (x >>> (24 : UInt32)).toUInt8 |>.push (x >>> (16 : UInt32)).toUInt8
    |>.push (x >>> (8 : UInt32)).toUInt8 |>.push x.toUInt8

def replicate (value : UInt8) (count : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity count
  for _ in [:count] do out := out.push value
  return out

def xor (a b : ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity a.size
  for i in [:a.size] do out := out.push (a[i]! ^^^ b[i]!)
  return out

end Bytes

namespace Word

@[inline] def zeroBit (x : UInt64) : UInt64 :=
  (1 : UInt64) ^^^ ((x ||| ((0 : UInt64) - x)) >>> (63 : UInt64))

/-- Unsigned subtraction borrow, as a word bit. -/
@[inline] def borrowBit (a b : UInt64) : UInt64 :=
  (((~~~a) &&& b) ||| (((~~~a) ||| b) &&& (a-b))) >>> (63 : UInt64)

end Word

namespace Words

@[inline] def readBE (data : ByteArray) (offset : Nat := 0) : Words :=
  ⟨Bytes.readBE64 data (offset+24), Bytes.readBE64 data (offset+16),
   Bytes.readBE64 data (offset+8), Bytes.readBE64 data offset⟩

@[noinline] def toBE (a : Words) : ByteArray :=
  Bytes.pushBE64 (Bytes.pushBE64 (Bytes.pushBE64
    (Bytes.pushBE64 (ByteArray.emptyWithCapacity 32) a.w3) a.w2) a.w1) a.w0

@[inline] def zeroBit (a : Words) : UInt64 := Word.zeroBit (a.w0 ||| a.w1 ||| a.w2 ||| a.w3)

/-- Full-width unsigned comparison with fixed-address limb access. -/
@[noinline] def lessThanBit (a b : Words) : UInt64 :=
  let borrow0 := Word.borrowBit a.w0 b.w0
  let d1 := a.w1 - b.w1
  let borrow1 := (Word.borrowBit a.w1 b.w1) ||| (Word.borrowBit d1 borrow0)
  let d2 := a.w2 - b.w2
  let borrow2 := (Word.borrowBit a.w2 b.w2) ||| (Word.borrowBit d2 borrow1)
  let d3 := a.w3 - b.w3
  (Word.borrowBit a.w3 b.w3) ||| (Word.borrowBit d3 borrow2)

def fieldModulus : Words := ⟨0xfffffffefffffc2f, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff⟩
def scalarModulus : Words := ⟨0xbfd25e8cd0364141, 0xbaaedce6af48a03b, 0xfffffffffffffffe, 0xffffffffffffffff⟩

end Words
end Secp256k1
