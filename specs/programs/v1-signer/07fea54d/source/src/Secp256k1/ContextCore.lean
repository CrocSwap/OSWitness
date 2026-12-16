import Secp256k1.Generator
import Secp256k1.Hash
import Std.Sync.Mutex

namespace Secp256k1.Context

/-- Immutable generator-blinding snapshot. Construction and all payload
    projections are private; a view can be retained independently of a handle. -/
structure View where
  private mk ::
  private blind : Scalar
  private initial : Jacobian
  private correction : Affine

private def rescale (point : Jacobian) (factor : FE) : Jacobian :=
  let square := factor.square
  ⟨point.x.mul square, point.y.mul (square.mul factor), point.z.mul factor⟩

/-- Construct from canonical, nonzero blinding values. The context factories
    mask zero values before this private boundary. -/
private def makeView (blind : Scalar) (factor : FE) : View :=
  let point := Jacobian.multiplyGenerator blind
  let nine := (point.double.double.double.add point).normalize
  ⟨blind, rescale point factor, ⟨nine.x, nine.y.neg, 0⟩⟩

private def defaultView : View := makeView Scalar.one FE.one

/-- (s+b)G + 8(bG) - 9(bG) = sG. The initial projective point is randomized
    before entering the comb, rather than merely rescaling its final output. -/
def View.multiply (view : View) (scalar : Scalar) : Jacobian :=
  Jacobian.multiplyGeneratorOffset (scalar.add view.blind) view.initial view.correction

private def viewFromWords (factorRaw blindRaw : Words) : View :=
  let factor := FE.ofWords factorRaw
  let factor := FE.select (factor.equalBit FE.zero) factor FE.one
  let blind := Scalar.ofWords blindRaw
  let blind := Scalar.select (blind.equalBit Scalar.zero) blind Scalar.one
  makeView blind factor

private def rerandomize (view : View) (seed : ByteArray) : View :=
  let first := RFC6979.next (RFC6979.start (view.blind.toWords.toBE ++ seed))
  let second := RFC6979.next first.2
  viewFromWords (Words.readBE first.1) (Words.readBE second.1)

/-- Managed context lifetime. Clones have separate mutation/consumption state.
    Destroying a handle does not revoke an explicitly retained immutable view.
    Native erasure, allocator and concurrent-RC semantics remain unproved. -/
structure Handle where
  private mk ::
  private state : Std.Mutex (Option View)

def create : IO Handle := return ⟨← Std.Mutex.new (some defaultView)⟩

def snapshot (context : Handle) : IO (Option View) := context.state.atomically get

def clone (context : Handle) : IO (Option Handle) := do
  let some view ← snapshot context | return none
  return some ⟨← Std.Mutex.new (some view)⟩

/-- A missing seed resets; a present seed has exactly 32 bytes, including an
    all-zero seed. Failure leaves the state unchanged. Internal blinding bytes
    are specific to this comb and are not C object representations. -/
def randomize (context : Handle) (seed : Option ByteArray := none) : IO Bool := do
  if seed.any (fun bytes => bytes.size != 32) then return false
  context.state.atomically do
    let some view ← get | return false
    let updated := match seed with
      | none => defaultView
      | some bytes => rerandomize view bytes
    set (some updated)
    return true

def destroy (context : Handle) : IO Unit := context.state.atomically (set (none : Option View))

def multiplyGenerator (context : Handle) (scalar : Scalar) : IO (Option Jacobian) := do
  return (← snapshot context).map (fun view => view.multiply scalar)

/- Private bridge for the native context adapter. The native context stores
   fixed-width bytes, not Lean object pointers: preallocated create/clone/destroy
   can then copy/clear caller-owned storage without allocating or freeing.
   These functions are not a public context import/export API. Only payloads
   produced by this bridge belong to the native adapter's live-context domain. -/
private structure Payload where
  blind : Words
  initialX : Words
  initialY : Words
  initialZ : Words
  correctionX : Words
  correctionY : Words
  infinityBit : UInt64

private def viewToPayload (view : View) : Payload :=
  ⟨view.blind.toWords, view.initial.x.toWords, view.initial.y.toWords,
   view.initial.z.toWords, view.correction.x.toWords, view.correction.y.toWords,
   view.correction.infinityBit⟩

private def viewFromPayload (payload : Payload) : View :=
  ⟨Scalar.ofWords payload.blind,
   ⟨FE.ofWords payload.initialX, FE.ofWords payload.initialY, FE.ofWords payload.initialZ⟩,
   ⟨FE.ofWords payload.correctionX, FE.ofWords payload.correctionY, payload.infinityBit⟩⟩

private def payloadBytes (payload : Payload) : ByteArray :=
  Bytes.pushBE64 (payload.blind.toBE ++ payload.initialX.toBE ++
    payload.initialY.toBE ++ payload.initialZ.toBE ++ payload.correctionX.toBE ++
    payload.correctionY.toBE) payload.infinityBit

private def payloadRead (bytes : ByteArray) : Payload :=
  ⟨Words.readBE bytes, Words.readBE bytes 32, Words.readBE bytes 64,
   Words.readBE bytes 96, Words.readBE bytes 128, Words.readBE bytes 160,
   Bytes.readBE64 bytes 192⟩

private def viewBytes (view : View) : ByteArray := payloadBytes (viewToPayload view)

/-- Fixed native default: blind=1, initial=G with z=1, correction=-9G.
    Its validity and exact word/byte binding are proved in ContextPayload.
    The C header is generated from these literal words; no Lean startup is
    needed to copy this payload into caller-owned preallocated storage. -/
private def nativeDefaultPayload : Payload :=
  ⟨⟨1, 0, 0, 0⟩,
   ⟨0x59f2815b16f81798, 0x029bfcdb2dce28d9, 0x55a06295ce870b07, 0x79be667ef9dcbbac⟩,
   ⟨0x9c47d08ffb10d4b8, 0xfd17b448a6855419, 0x5da4fbfc0e1108a8, 0x483ada7726a3c465⟩,
   ⟨1, 0, 0, 0⟩,
   ⟨0xc35f110dfc27ccbe, 0xe09796974c57e714, 0x09ad178a9f559abd, 0xacd484e2f0c7f653⟩,
   ⟨0xfa33d9d439b05ff8, 0x5227775bc8a071f0, 0x9bc7f68e89c49e16, 0x33cc76de4f582602⟩, 0⟩

private def nativeDefaultView : View := viewFromPayload nativeDefaultPayload

/-- Native-only trusted decoder. The C adapter supplies a live 200-byte opaque
    payload, then passes the owned view directly to exported signing bridges.
    This private function is not an unchecked Lean context import API. -/
@[export secp_lean_context_view]
private def payloadView (bytes : ByteArray) : View := viewFromPayload (payloadRead bytes)

/-- Checked against the compiled C bytes at runtime bootstrap. Preallocated
    lifecycle operations use the static native copy before Lean initializes. -/
@[export secp_lean_context_payload_default]
private def payloadDefault (_ : Unit) : ByteArray := payloadBytes nativeDefaultPayload

/-- A null seed resets. Native callers supply exactly 200 live-context bytes.
    The payload is opaque library-owned state, not untrusted serialized input. -/
@[export secp_lean_context_payload_randomize]
private def payloadRandomize (bytes seed : ByteArray) (present : UInt8) : Option ByteArray :=
  if bytes.size != 200 || (present != 0 && seed.size != 32) then none else
    some (viewBytes (if present == 0 then nativeDefaultView
      else rerandomize (viewFromPayload (payloadRead bytes)) seed))

/-- Fixed-width raw public-key result: status byte followed by canonical x/y.
    Invalid secret scalars select one, complete the secret-bearing arithmetic,
    and release validity only at the result boundary. The C adapter clears the
    caller's opaque key when the status is zero. -/
@[export secp_lean_context_payload_public_key]
private def payloadPublicKey (bytes secret : ByteArray) : Option ByteArray :=
  if bytes.size != 200 || secret.size != 32 then none else
    let raw := Words.readBE secret
    let valid := raw.lessThanBit Words.scalarModulus &&& ((1 : UInt64) ^^^ raw.zeroBit)
    let scalar := Scalar.select valid Scalar.one (Scalar.ofWords raw)
    let view := viewFromPayload (payloadRead bytes)
    let point := (view.multiply scalar).normalize
    some ((ByteArray.emptyWithCapacity 65).push valid.toUInt8 ++
      point.x.toWords.toBE ++ point.y.toWords.toBE)

end Secp256k1.Context
