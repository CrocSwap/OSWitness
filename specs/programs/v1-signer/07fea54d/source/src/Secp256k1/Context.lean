import Secp256k1.ContextCore
import Secp256k1.Keys
import Secp256k1.Schnorr
import Secp256k1.ECDSA
import Secp256k1.Recovery
import Secp256k1.EllSwift
import Secp256k1.MuSig

namespace Secp256k1.Context

/-- Each operation snapshots once. Randomization or destruction after that
    snapshot does not revoke the immutable view used by the in-flight call.
    Native lifetime, erasure and concurrent reference-count traces are unproved. -/
def publicKey (context : Handle) (key : SecretKey) : IO (Option PublicKey) := do
  return (← snapshot context).map (fun view => key.publicKeyWithView view)

def keyPair (context : Handle) (key : SecretKey) : IO (Option KeyPair) := do
  return (← snapshot context).map (fun view => key.keyPairWithView view)

def tweakKeyPairXOnly (context : Handle) (pair : KeyPair) (tweak : ByteArray) : IO (Option KeyPair) := do
  return (← snapshot context).bind (fun view => pair.tweakXOnlyWithView view tweak)

def signECDSA (context : Handle) (key : SecretKey) (message : ByteArray)
    (extra : Option ByteArray := none) : IO (Option ECDSA.Signature) := do
  return (← snapshot context).bind (fun view => ECDSA.signWithView view key message extra)

def signECDSAWithNonce (context : Handle) (key : SecretKey) (message : ByteArray)
    (nonce : ECDSA.NonceFunction) : IO (Option ECDSA.Signature) := do
  return (← snapshot context).bind (fun view => ECDSA.signWithNonceAndView view key message nonce)

def signRecoverable (context : Handle) (key : SecretKey) (message : ByteArray)
    (extra : Option ByteArray := none) : IO (Option Recovery.Signature) := do
  return (← snapshot context).bind (fun view => Recovery.signWithView view key message extra)

def signRecoverableWithNonce (context : Handle) (key : SecretKey) (message : ByteArray)
    (nonce : ECDSA.NonceFunction) : IO (Option Recovery.Signature) := do
  return (← snapshot context).bind (fun view => Recovery.signWithNonceAndView view key message nonce)

def signSchnorr (context : Handle) (key : SecretKey) (message aux : ByteArray) : IO (Option ByteArray) := do
  return (← snapshot context).bind (fun view => Schnorr.signWithView view key message aux)

def signSchnorrWithNonce (context : Handle) (key : SecretKey) (message : ByteArray)
    (nonce : Schnorr.NonceFn) : IO (Option ByteArray) := do
  return (← snapshot context).bind (fun view => Schnorr.signWithNonceAndView view key message nonce)

def signSchnorrKeyPair (context : Handle) (pair : KeyPair) (message aux : ByteArray) : IO (Option ByteArray) := do
  return (← snapshot context).bind (fun view => Schnorr.signKeyPairWithView view pair message aux)

def signSchnorrKeyPairCustom (context : Handle) (pair : KeyPair) (message : ByteArray)
    (nonce : Option Schnorr.NonceFn := none) (aux : Option ByteArray := none) : IO (Option ByteArray) := do
  return (← snapshot context).bind (fun view => Schnorr.signKeyPairCustomWithView view pair message nonce aux)

/-! ### Unchecked context signers (no FR0)
Each `*Unchecked` twin below snapshots the context and calls the corresponding UNCHECKED signer. Fault-injection
risk tradeoff: a fault during signing can release a wrong signature that leaks the secret key; the checked default
of the same name without the suffix refuses to release such a signature. Faster, but these carry NO FR0 claim
(claim grade: functional only). -/

/-- UNCHECKED twin of `signECDSA`: no FR0 verify; fault-injection risk (see section note); no FR0 claim. -/
def signECDSAUnchecked (context : Handle) (key : SecretKey) (message : ByteArray)
    (extra : Option ByteArray := none) : IO (Option ECDSA.Signature) := do
  return (← snapshot context).bind (fun view => ECDSA.signWithViewUnchecked view key message extra)

/-- UNCHECKED twin of `signECDSAWithNonce`: no FR0 verify; fault-injection risk; no FR0 claim. -/
def signECDSAWithNonceUnchecked (context : Handle) (key : SecretKey) (message : ByteArray)
    (nonce : ECDSA.NonceFunction) : IO (Option ECDSA.Signature) := do
  return (← snapshot context).bind (fun view => ECDSA.signWithNonceAndViewUnchecked view key message nonce)

/-- UNCHECKED twin of `signRecoverable`: no FR0 verify; fault-injection risk; no FR0 claim. -/
def signRecoverableUnchecked (context : Handle) (key : SecretKey) (message : ByteArray)
    (extra : Option ByteArray := none) : IO (Option Recovery.Signature) := do
  return (← snapshot context).bind (fun view => Recovery.signWithViewUnchecked view key message extra)

/-- UNCHECKED twin of `signRecoverableWithNonce`: no FR0 verify; fault-injection risk; no FR0 claim. -/
def signRecoverableWithNonceUnchecked (context : Handle) (key : SecretKey) (message : ByteArray)
    (nonce : ECDSA.NonceFunction) : IO (Option Recovery.Signature) := do
  return (← snapshot context).bind (fun view => Recovery.signWithNonceAndViewUnchecked view key message nonce)

/-- UNCHECKED twin of `signSchnorr`: no FR0 verify; fault-injection risk; no FR0 claim. -/
def signSchnorrUnchecked (context : Handle) (key : SecretKey) (message aux : ByteArray) : IO (Option ByteArray) := do
  return (← snapshot context).bind (fun view => Schnorr.signWithViewUnchecked view key message aux)

/-- UNCHECKED twin of `signSchnorrWithNonce`: no FR0 verify; fault-injection risk; no FR0 claim. -/
def signSchnorrWithNonceUnchecked (context : Handle) (key : SecretKey) (message : ByteArray)
    (nonce : Schnorr.NonceFn) : IO (Option ByteArray) := do
  return (← snapshot context).bind (fun view => Schnorr.signWithNonceAndViewUnchecked view key message nonce)

/-- UNCHECKED twin of `signSchnorrKeyPair`: no FR0 verify; fault-injection risk; no FR0 claim. -/
def signSchnorrKeyPairUnchecked (context : Handle) (pair : KeyPair) (message aux : ByteArray) :
    IO (Option ByteArray) := do
  return (← snapshot context).bind (fun view => Schnorr.signKeyPairWithViewUnchecked view pair message aux)

/-- UNCHECKED twin of `signSchnorrKeyPairCustom`: no FR0 verify; fault-injection risk; no FR0 claim. -/
def signSchnorrKeyPairCustomUnchecked (context : Handle) (pair : KeyPair) (message : ByteArray)
    (nonce : Option Schnorr.NonceFn := none) (aux : Option ByteArray := none) : IO (Option ByteArray) := do
  return (← snapshot context).bind (fun view => Schnorr.signKeyPairCustomWithViewUnchecked view pair message nonce aux)

def createEllSwift (context : Handle) (key : SecretKey) (aux : Option ByteArray := none) : IO (Option ByteArray) := do
  return (← snapshot context).bind (fun view => EllSwift.createWithView view key aux)

def createEllSwiftRaw (context : Handle) (secret : ByteArray)
    (aux : Option ByteArray := none) : IO (Option EllSwift.CreateResult) := do
  return (← snapshot context).bind (fun view => EllSwift.createRawWithView view secret aux)

/-- A dead context fails before consuming the randomness handle. A live call
    retains its immutable view for both nonce points, even if the context is
    subsequently randomized or destroyed. Optional-length failure also precedes
    consumption, as in the ordinary typed nonce-generation entry point. -/
def nonceGenMuSig (context : Handle) (randomness : MuSig.SecretRandomness) (publicKey : PublicKey)
    (key : Option SecretKey := none) (message : Option ByteArray := none)
    (cache : Option MuSig.KeyAggCache := none) (extra : Option ByteArray := none)
    : IO (Option (MuSig.SecretNonce × MuSig.PublicNonce)) := do
  let some view ← snapshot context | return none
  MuSig.nonceGenWithView view randomness publicKey key message cache extra

def nonceGenMuSigWithAggregateKey (context : Handle) (randomness : MuSig.SecretRandomness)
    (publicKey : PublicKey) (key : Option SecretKey := none) (message : Option ByteArray := none)
    (aggregateKey : Option XOnlyPublicKey := none) (extra : Option ByteArray := none)
    : IO (Option (MuSig.SecretNonce × MuSig.PublicNonce)) := do
  let some view ← snapshot context | return none
  MuSig.nonceGenWithAggregateKeyAndView view randomness publicKey key message aggregateKey extra

/-- The caller must not repeat a counter for the same key, including across
    different context handles and randomized snapshots. -/
def nonceGenMuSigCounter (context : Handle) (counter : UInt64) (pair : KeyPair)
    (message : Option ByteArray := none) (cache : Option MuSig.KeyAggCache := none)
    (extra : Option ByteArray := none) : IO (Option (MuSig.SecretNonce × MuSig.PublicNonce)) := do
  let some view ← snapshot context | return none
  MuSig.nonceGenCounterWithView view counter pair message cache extra

end Secp256k1.Context
