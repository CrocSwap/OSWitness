import Secp256k1.SHA256Core
import Secp256k1.Scalar

namespace Secp256k1
namespace SHA256

/-- One-shot SHA-256. Only lengths/offsets control loops and padding branches.
    Message bytes enter the fixed-width compression circuit. -/
def hash (message : ByteArray) : ByteArray := Id.run do
  if message.size ≥ 2^61 then panic! "SHA-256 message exceeds its length domain"
  let mut state := initial
  let full := message.size / 64
  for i in [:full] do state := compressBytes state message (64*i)
  let mut tail := (message.extract (64*full) message.size).push 0x80
  let padding := (119 - message.size % 64) % 64
  for _ in [:padding] do tail := tail.push 0
  tail := Bytes.pushBE64 tail (message.size.toUInt64 * (8 : UInt64))
  state := compressBytes state tail 0
  if tail.size == 128 then state := compressBytes state tail 64
  return state.toBytes

def tagged (tag message : ByteArray) : ByteArray :=
  let tagHash := hash tag
  hash (tagHash ++ tagHash ++ message)

def hmac (key message : ByteArray) : ByteArray := Id.run do
  let key := if key.size > 64 then hash key else key
  let mut inner := ByteArray.emptyWithCapacity 64
  let mut outer := ByteArray.emptyWithCapacity 64
  for i in [:64] do
    let byte := if i < key.size then key[i]! else (0 : UInt8)
    inner := inner.push (byte ^^^ (0x36 : UInt8))
    outer := outer.push (byte ^^^ (0x5c : UInt8))
  return hash (outer ++ hash (inner ++ message))

end SHA256

namespace RFC6979

/-- RFC6979 HMAC-SHA256 state; retry is public protocol state. -/
structure State where
  k : ByteArray
  v : ByteArray
  retry : Bool

def start (keyData : ByteArray) : State :=
  let v := Bytes.replicate 1 32
  let k := Bytes.replicate 0 32
  let k := SHA256.hmac k (v ++ (Bytes.replicate 0 1) ++ keyData)
  let v := SHA256.hmac k v
  let k := SHA256.hmac k (v ++ (Bytes.replicate 1 1) ++ keyData)
  let v := SHA256.hmac k v
  ⟨k, v, false⟩

/-- One 32-byte generate call, matching upstream's retry update between calls. -/
def next (state : State) : ByteArray × State :=
  let k := if state.retry then SHA256.hmac state.k (state.v ++ Bytes.replicate 0 1) else state.k
  let v := if state.retry then SHA256.hmac k state.v else state.v
  let v := SHA256.hmac k v
  (v, ⟨k, v, true⟩)

/-- Match the upstream UInt32 postincrement loop, including wraparound. The
    attempt index is public; no termination certificate is asserted. -/
private def nonceLoop (state : State) (counter index : UInt32) : ByteArray :=
  let (value,nextState) := next state
  let nextIndex := index+(1 : UInt32)
  if nextIndex <= counter then nonceLoop nextState counter nextIndex else value
partial_fixpoint

/-- Standalone upstream nonce function. The raw key is exactly32 bytes but is
    not required to be a valid scalar. Reduce the message modulo n, then seed
    key||message_mod_n||optional_data32||optional_algorithm16 in that order.
    Optional configuration, lengths and counter are public. -/
def nonce (message key : ByteArray) (counter : UInt32)
    (data : Option ByteArray := none) (algorithm : Option ByteArray := none) : Option ByteArray := do
  if message.size != 32 || key.size != 32 then none else
    let extra ← match data with
      | none => some ByteArray.empty
      | some bytes => if bytes.size == 32 then some bytes else none
    let domain ← match algorithm with
      | none => some ByteArray.empty
      | some bytes => if bytes.size == 16 then some bytes else none
    let reduced := (Scalar.ofWords (Words.readBE message)).toWords.toBE
    some (nonceLoop (start (key ++ reduced ++ extra ++ domain)) counter 0)

end RFC6979
end Secp256k1
