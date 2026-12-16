import Secp256k1.Keys
import Secp256k1.PublicVerification
import Secp256k1.PublicInverse
import Secp256k1.CanonicalBits

namespace Secp256k1.Schnorr

private def auxTag : ByteArray := "BIP0340/aux".toUTF8
private def nonceTag : ByteArray := "BIP0340/nonce".toUTF8
private def challengeTag : ByteArray := "BIP0340/challenge".toUTF8

private def challenge (r publicKey message : ByteArray) : Scalar :=
  Scalar.ofWords (Words.readBE (SHA256.tagged challengeTag (r ++ publicKey ++ message)))

/-- BIP-340 signing with explicit 32-byte auxiliary input and arbitrary public
    message length. Secret parity decisions select scalar values using masks.
    Returns none on wrong aux length or a zero derived nonce, as specified.
    This API has functional tests but no native side-channel certificate yet. -/
private def signKeyPairCore (pair : KeyPair) (message aux : ByteArray) : Option (ByteArray × FE × FE) :=
  if aux.size != 32 then none else
    let point := pair.publicKey.point
    let d := Scalar.select (point.y.l0 &&& (1 : UInt64)) pair.secret.scalar pair.secret.scalar.neg
    let publicKey := point.x.toWords.toBE
    let masked := Bytes.xor d.toWords.toBE (SHA256.tagged auxTag aux)
    let rand := SHA256.tagged nonceTag (masked ++ publicKey ++ message)
    let nonce := Scalar.ofWords (Words.readBE rand)
    let valid := (1 : UInt64) ^^^ nonce.equalBit Scalar.zero
    let nonce := Scalar.select valid Scalar.one nonce
    let rPoint := (Jacobian.multiplyGenerator nonce).normalize
    let k := Scalar.select (rPoint.y.l0 &&& (1 : UInt64)) nonce nonce.neg
    let r := rPoint.x.toWords.toBE
    let e := challenge r publicKey message
    let s := k.add (e.mul d)
    let signature := r ++ s.toWords.toBE
    if valid == 1 then some (signature, rPoint.x, FE.select (rPoint.y.l0 &&& (1 : UInt64)) rPoint.y rPoint.y.neg) else none

/-- Fixed-width callback response. Zero status fails; any nonzero status succeeds.
    The nonce is reduced modulo n, including when the callback returns >=n. -/
structure NonceResult where
  nonce : Words
  status : UInt64

/-- Message, parity-adjusted secret bytes, x-only public bytes and algorithm tag.
    Capture application data in the closure. Callback control flow, allocation,
    ownership and timing require their own secret-independent contract. -/
abbrev NonceFn := ByteArray → ByteArray → ByteArray → ByteArray → NonceResult

/-- Upstream BIP-340 nonce function, including generic algorithm tagging and
    absent auxiliary data (equivalent to 32 zero bytes). Input sizes/configuration
    are public. The signing caller supplies 32-byte key/public inputs. -/
def nonceBIP340 (message secret32 public32 algorithm : ByteArray)
    (aux : Option ByteArray := none) : NonceResult :=
  let auxiliary := aux.getD (Bytes.replicate 0 32)
  if secret32.size != 32 || public32.size != 32 || auxiliary.size != 32 then
    ⟨⟨0,0,0,0⟩,0⟩
  else
    let masked := Bytes.xor secret32 (SHA256.tagged auxTag auxiliary)
    ⟨Words.readBE (SHA256.tagged algorithm (masked ++ public32 ++ message)),1⟩

/-- Custom hardened nonce signing. Callback failure and a nonce zero modulo n
    select a dummy nonce, complete the arithmetic, and fail at the result boundary.
    Public callback configuration and a separately reviewed callback are required;
    no source/native callback ownership or trace certificate is claimed. -/
private def signKeyPairWithNonceCore (pair : KeyPair) (message : ByteArray) (nonceFn : NonceFn) : Option (ByteArray × FE × FE) :=
  let point := pair.publicKey.point
  let d := Scalar.select (point.y.l0 &&& (1 : UInt64)) pair.secret.scalar pair.secret.scalar.neg
  let publicKey := point.x.toWords.toBE
  let response := nonceFn message d.toWords.toBE publicKey nonceTag
  let nonce := Scalar.ofWords response.nonce
  let valid := ((1 : UInt64) ^^^ Word.zeroBit response.status) &&&
    ((1 : UInt64) ^^^ nonce.equalBit Scalar.zero)
  let nonce := Scalar.select valid Scalar.one nonce
  let rPoint := (Jacobian.multiplyGenerator nonce).normalize
  let k := Scalar.select (rPoint.y.l0 &&& (1 : UInt64)) nonce nonce.neg
  let r := rPoint.x.toWords.toBE
  let e := challenge r publicKey message
  let s := k.add (e.mul d)
  let signature := r ++ s.toWords.toBE
  if valid == 1 then some (signature, rPoint.x, FE.select (rPoint.y.l0 &&& (1 : UInt64)) rPoint.y rPoint.y.neg) else none

/-- Cached signing with nonce multiplication through a randomized view. -/
private def signKeyPairWithViewCore (view : Context.View) (pair : KeyPair) (message aux : ByteArray) : Option (ByteArray × FE × FE) :=
  if aux.size != 32 then none else
    let point := pair.publicKey.point
    let d := Scalar.select (point.y.l0 &&& (1 : UInt64)) pair.secret.scalar pair.secret.scalar.neg
    let publicKey := point.x.toWords.toBE
    let masked := Bytes.xor d.toWords.toBE (SHA256.tagged auxTag aux)
    let rand := SHA256.tagged nonceTag (masked ++ publicKey ++ message)
    let nonce := Scalar.ofWords (Words.readBE rand)
    let valid := (1 : UInt64) ^^^ nonce.equalBit Scalar.zero
    let nonce := Scalar.select valid Scalar.one nonce
    let rPoint := (view.multiply nonce).normalize
    let k := Scalar.select (rPoint.y.l0 &&& (1 : UInt64)) nonce nonce.neg
    let r := rPoint.x.toWords.toBE
    let e := challenge r publicKey message
    let s := k.add (e.mul d)
    let signature := r ++ s.toWords.toBE
    if valid == 1 then some (signature, rPoint.x, FE.select (rPoint.y.l0 &&& (1 : UInt64)) rPoint.y rPoint.y.neg) else none

private def signKeyPairWithNonceAndViewCore (view : Context.View) (pair : KeyPair) (message : ByteArray) (nonceFn : NonceFn) : Option (ByteArray × FE × FE) :=
  let point := pair.publicKey.point
  let d := Scalar.select (point.y.l0 &&& (1 : UInt64)) pair.secret.scalar pair.secret.scalar.neg
  let publicKey := point.x.toWords.toBE
  let response := nonceFn message d.toWords.toBE publicKey nonceTag
  let nonce := Scalar.ofWords response.nonce
  let valid := ((1 : UInt64) ^^^ Word.zeroBit response.status) &&&
    ((1 : UInt64) ^^^ nonce.equalBit Scalar.zero)
  let nonce := Scalar.select valid Scalar.one nonce
  let rPoint := (view.multiply nonce).normalize
  let k := Scalar.select (rPoint.y.l0 &&& (1 : UInt64)) nonce nonce.neg
  let r := rPoint.x.toWords.toBE
  let e := challenge r publicKey message
  let s := k.add (e.mul d)
  let signature := r ++ s.toWords.toBE
  if valid == 1 then some (signature, rPoint.x, FE.select (rPoint.y.l0 &&& (1 : UInt64)) rPoint.y rPoint.y.neg) else none

/-- `verifyKey`'s final test on its computed point T = s*G - e*P: after normalization (variable-time public
    inverse) T is finite, has even y, and its x equals r. -/
def normalizedMatches (t : Jacobian) (r : Words) : Bool :=
  let rPoint := PublicInverse.normalize t
  rPoint.isInfinityBit == 0 && (rPoint.y.l0 &&& (1 : UInt64)) == 0 && rPoint.x.equalBit (FE.ofWords r) == 1

/-- Verification inputs are public. Reject noncanonical r/s before arithmetic. -/
def verifyKey (point : XOnlyPublicKey) (message signature : ByteArray) : Bool :=
  if signature.size != 64 then false else
    let r := Words.readBE signature
    let s := Words.readBE signature 32
    if r.lessThanBit Words.fieldModulus != 1 || s.lessThanBit Words.scalarModulus != 1 then false else
      let e := challenge (signature.extract 0 32) point.serialize message
      normalizedMatches (PublicVerification.multiply point.point (Scalar.ofWords s) e.neg) r

def verify (publicKey message signature : ByteArray) : Bool :=
  match XOnlyPublicKey.parse publicKey with
  | none => false
  | some key => verifyKey key message signature

/-! ## FR0: sign-then-verify at the result boundary
Every public signing entry point returns a signature only if `verifyKey` accepts it against the keypair's STORED
x-only public key (`pair.toXOnly`); otherwise `none`. The boundary decides this with `fastCheck`, which reuses the
nonce point R computed while signing (the signing cores return its affine x and the even-adjusted y): it runs
`verifyKey`'s own range checks, challenge and double multiplication T = s*G - e*P, but instead of inverting T's z
it compares T with R projectively (T.x = R.x*z^2, T.y = R.y*z^3) and checks R.x = r, R.y even. Soundness
(`Secp256k1.Spec.FR0Fast.schnorr_fastCheck_sound`) holds for ANY supplied R: fastCheck = true -> verifyKey = true.
If a representation precondition fails (never for library-produced values) it falls back to `verifyKey`'s tail. -/

/-- The fast replacement of `normalizedMatches` given the signer's nonce point R = (rx, ry): T finite, ry even,
    rx = r, and T = R projectively (T.x = rx*z^2, T.y = ry*z^3); no inversion. -/
def projectiveMatches (t : Jacobian) (r : Words) (rx ry : FE) : Bool :=
  let z2 := t.z.square
  t.isInfinityBit == 0 && (ry.l0 &&& (1 : UInt64)) == 0 && rx.equalBit (FE.ofWords r) == 1 &&
    t.x.equalBit (rx.mul z2) == 1 && t.y.equalBit ((ry.mul z2).mul t.z) == 1

/-- FR0 check, optimized (see above). All inputs are public (R is determined by the released signature). -/
def fastCheck (point : XOnlyPublicKey) (message signature : ByteArray) (rx ry : FE) : Bool :=
  if signature.size != 64 then false else
    let r := Words.readBE signature
    let s := Words.readBE signature 32
    if r.lessThanBit Words.fieldModulus != 1 || s.lessThanBit Words.scalarModulus != 1 then false else
      let e := challenge (signature.extract 0 32) point.serialize message
      let t := PublicVerification.multiply point.point (Scalar.ofWords s) e.neg
      if t.isCanonical && rx.isCanonical && ry.isCanonical then projectiveMatches t r rx ry
      else normalizedMatches t r

/-- FR0 result boundary: keep a candidate signature (with its nonce point R = (rx, ry)) only if it verifies against
    the stored public key, as decided by `fastCheck`. -/
def checkedSig (pair : KeyPair) (message : ByteArray) (result : Option (ByteArray × FE × FE)) : Option ByteArray :=
  result.bind fun (signature, rx, ry) => if fastCheck pair.toXOnly message signature rx ry then some signature else none

/-- UNCHECKED BIP-340 signing with a keypair and 32-byte auxiliary randomness: computes the BIP-340 signature WITHOUT the FR0 sign-then-verify check. Fault-injection risk
    tradeoff: a fault during signing (e.g. a glitched nonce, parity or scalar step) can release a wrong signature
    that leaks the secret key; the checked default `Schnorr.signKeyPair` refuses to release such a signature. Faster, but
    carries NO FR0 claim (claim grade: functional only). Prefer `Schnorr.signKeyPair`. -/
def signKeyPairUnchecked (pair : KeyPair) (message aux : ByteArray) : Option ByteArray :=
  (signKeyPairCore pair message aux).map (·.1)

/-- UNCHECKED BIP-340 signing with a keypair and a custom nonce function: computes the BIP-340 signature WITHOUT the FR0 sign-then-verify check. Fault-injection risk
    tradeoff: a fault during signing (e.g. a glitched nonce, parity or scalar step) can release a wrong signature
    that leaks the secret key; the checked default `Schnorr.signKeyPairWithNonce` refuses to release such a signature. Faster, but
    carries NO FR0 claim (claim grade: functional only). Prefer `Schnorr.signKeyPairWithNonce`. -/
def signKeyPairWithNonceUnchecked (pair : KeyPair) (message : ByteArray) (nonceFn : NonceFn) : Option ByteArray :=
  (signKeyPairWithNonceCore pair message nonceFn).map (·.1)

/-- UNCHECKED BIP-340 signing with a keypair through a randomized context view: computes the BIP-340 signature WITHOUT the FR0 sign-then-verify check. Fault-injection risk
    tradeoff: a fault during signing (e.g. a glitched nonce, parity or scalar step) can release a wrong signature
    that leaks the secret key; the checked default `Schnorr.signKeyPairWithView` refuses to release such a signature. Faster, but
    carries NO FR0 claim (claim grade: functional only). Prefer `Schnorr.signKeyPairWithView`. -/
def signKeyPairWithViewUnchecked (view : Context.View) (pair : KeyPair) (message aux : ByteArray) : Option ByteArray :=
  (signKeyPairWithViewCore view pair message aux).map (·.1)

/-- UNCHECKED BIP-340 signing with a keypair and a custom nonce function through a context view: computes the BIP-340 signature WITHOUT the FR0 sign-then-verify check. Fault-injection risk
    tradeoff: a fault during signing (e.g. a glitched nonce, parity or scalar step) can release a wrong signature
    that leaks the secret key; the checked default `Schnorr.signKeyPairWithNonceAndView` refuses to release such a signature. Faster, but
    carries NO FR0 claim (claim grade: functional only). Prefer `Schnorr.signKeyPairWithNonceAndView`. -/
def signKeyPairWithNonceAndViewUnchecked (view : Context.View) (pair : KeyPair) (message : ByteArray)
    (nonceFn : NonceFn) : Option ByteArray :=
  (signKeyPairWithNonceAndViewCore view pair message nonceFn).map (·.1)

/-- UNCHECKED BIP-340 signing with a secret key and a custom nonce function: computes the BIP-340 signature WITHOUT the FR0 sign-then-verify check. Fault-injection risk
    tradeoff: a fault during signing (e.g. a glitched nonce, parity or scalar step) can release a wrong signature
    that leaks the secret key; the checked default `Schnorr.signWithNonce` refuses to release such a signature. Faster, but
    carries NO FR0 claim (claim grade: functional only). Prefer `Schnorr.signWithNonce`. -/
def signWithNonceUnchecked (key : SecretKey) (message : ByteArray) (nonceFn : NonceFn) : Option ByteArray :=
  signKeyPairWithNonceUnchecked key.keyPair message nonceFn

/-- UNCHECKED typed custom signing (optional nonce function / default aux): computes the BIP-340 signature WITHOUT the FR0 sign-then-verify check. Fault-injection risk
    tradeoff: a fault during signing (e.g. a glitched nonce, parity or scalar step) can release a wrong signature
    that leaks the secret key; the checked default `Schnorr.signKeyPairCustom` refuses to release such a signature. Faster, but
    carries NO FR0 claim (claim grade: functional only). Prefer `Schnorr.signKeyPairCustom`. -/
def signKeyPairCustomUnchecked (pair : KeyPair) (message : ByteArray)
    (nonceFn : Option NonceFn := none) (aux : Option ByteArray := none) : Option ByteArray :=
  signKeyPairWithNonceUnchecked pair message
    (nonceFn.getD (fun msg secret publicKey algorithm => nonceBIP340 msg secret publicKey algorithm aux))

/-- UNCHECKED BIP-340 signing with a secret key and 32-byte auxiliary randomness: computes the BIP-340 signature WITHOUT the FR0 sign-then-verify check. Fault-injection risk
    tradeoff: a fault during signing (e.g. a glitched nonce, parity or scalar step) can release a wrong signature
    that leaks the secret key; the checked default `Schnorr.sign` refuses to release such a signature. Faster, but
    carries NO FR0 claim (claim grade: functional only). Prefer `Schnorr.sign`. -/
def signUnchecked (key : SecretKey) (message aux : ByteArray) : Option ByteArray :=
  signKeyPairUnchecked key.keyPair message aux

/-- UNCHECKED BIP-340 signing with a secret key through a randomized context view: computes the BIP-340 signature WITHOUT the FR0 sign-then-verify check. Fault-injection risk
    tradeoff: a fault during signing (e.g. a glitched nonce, parity or scalar step) can release a wrong signature
    that leaks the secret key; the checked default `Schnorr.signWithView` refuses to release such a signature. Faster, but
    carries NO FR0 claim (claim grade: functional only). Prefer `Schnorr.signWithView`. -/
def signWithViewUnchecked (view : Context.View) (key : SecretKey) (message aux : ByteArray) : Option ByteArray :=
  signKeyPairWithViewUnchecked view (key.keyPairWithView view) message aux

/-- UNCHECKED BIP-340 signing with a secret key and a custom nonce function through a context view: computes the BIP-340 signature WITHOUT the FR0 sign-then-verify check. Fault-injection risk
    tradeoff: a fault during signing (e.g. a glitched nonce, parity or scalar step) can release a wrong signature
    that leaks the secret key; the checked default `Schnorr.signWithNonceAndView` refuses to release such a signature. Faster, but
    carries NO FR0 claim (claim grade: functional only). Prefer `Schnorr.signWithNonceAndView`. -/
def signWithNonceAndViewUnchecked (view : Context.View) (key : SecretKey) (message : ByteArray)
    (nonceFn : NonceFn) : Option ByteArray :=
  signKeyPairWithNonceAndViewUnchecked view (key.keyPairWithView view) message nonceFn

/-- UNCHECKED typed custom signing through a randomized context view: computes the BIP-340 signature WITHOUT the FR0 sign-then-verify check. Fault-injection risk
    tradeoff: a fault during signing (e.g. a glitched nonce, parity or scalar step) can release a wrong signature
    that leaks the secret key; the checked default `Schnorr.signKeyPairCustomWithView` refuses to release such a signature. Faster, but
    carries NO FR0 claim (claim grade: functional only). Prefer `Schnorr.signKeyPairCustomWithView`. -/
def signKeyPairCustomWithViewUnchecked (view : Context.View) (pair : KeyPair) (message : ByteArray)
    (nonceFn : Option NonceFn := none) (aux : Option ByteArray := none) : Option ByteArray :=
  signKeyPairWithNonceAndViewUnchecked view pair message
    (nonceFn.getD (fun msg secret publicKey algorithm => nonceBIP340 msg secret publicKey algorithm aux))

/-- BIP-340 signing with a keypair and explicit 32-byte auxiliary input (arbitrary message length), FR0-checked:
    the result verifies against the stored x-only public key. -/
def signKeyPair (pair : KeyPair) (message aux : ByteArray) : Option ByteArray :=
  checkedSig pair message (signKeyPairCore pair message aux)

/-- Custom hardened nonce signing, FR0-checked. -/
def signKeyPairWithNonce (pair : KeyPair) (message : ByteArray) (nonceFn : NonceFn) : Option ByteArray :=
  checkedSig pair message (signKeyPairWithNonceCore pair message nonceFn)

/-- Cached signing with nonce multiplication through a randomized view, FR0-checked. -/
def signKeyPairWithView (view : Context.View) (pair : KeyPair) (message aux : ByteArray) : Option ByteArray :=
  checkedSig pair message (signKeyPairWithViewCore view pair message aux)

/-- Custom nonce signing through a randomized view, FR0-checked. -/
def signKeyPairWithNonceAndView (view : Context.View) (pair : KeyPair) (message : ByteArray) (nonceFn : NonceFn) :
    Option ByteArray :=
  checkedSig pair message (signKeyPairWithNonceAndViewCore view pair message nonceFn)

/-- Secret-key signing with a custom nonce function, FR0-checked. -/
def signWithNonce (key : SecretKey) (message : ByteArray) (nonceFn : NonceFn) : Option ByteArray :=
  signKeyPairWithNonce key.keyPair message nonceFn

/-- Typed custom signing with optional nonce function/default aux, FR0-checked. A custom
    closure carries its own application data; aux is used only by the default
    BIP-340 nonce function. Configuration is public. -/
def signKeyPairCustom (pair : KeyPair) (message : ByteArray)
    (nonceFn : Option NonceFn := none) (aux : Option ByteArray := none) : Option ByteArray :=
  signKeyPairWithNonce pair message
    (nonceFn.getD (fun msg secret publicKey algorithm => nonceBIP340 msg secret publicKey algorithm aux))

/-- Secret-key BIP-340 signing, FR0-checked. -/
def sign (key : SecretKey) (message aux : ByteArray) : Option ByteArray :=
  signKeyPair key.keyPair message aux

/-- Secret-key signing through a randomized view, FR0-checked. -/
def signWithView (view : Context.View) (key : SecretKey) (message aux : ByteArray) : Option ByteArray :=
  signKeyPairWithView view (key.keyPairWithView view) message aux

/-- Secret-key custom nonce signing through a randomized view, FR0-checked. -/
def signWithNonceAndView (view : Context.View) (key : SecretKey) (message : ByteArray)
    (nonceFn : NonceFn) : Option ByteArray :=
  signKeyPairWithNonceAndView view (key.keyPairWithView view) message nonceFn

/-- Typed custom signing through a randomized view, FR0-checked. -/
def signKeyPairCustomWithView (view : Context.View) (pair : KeyPair) (message : ByteArray)
    (nonceFn : Option NonceFn := none) (aux : Option ByteArray := none) : Option ByteArray :=
  signKeyPairWithNonceAndView view pair message
    (nonceFn.getD (fun msg secret publicKey algorithm => nonceBIP340 msg secret publicKey algorithm aux))

end Secp256k1.Schnorr

namespace Secp256k1.Schnorr.Native

@[export secp_lean_schnorr_prepare]
private def signingInputs (pair : KeyPair) : ByteArray :=
  let point := pair.publicKey.point
  let secret := Scalar.select (point.y.l0 &&& 1) pair.secret.scalar pair.secret.scalar.neg
  secret.toWords.toBE ++ point.x.toWords.toBE

/-- Owned state between native nonce multiplication and challenge hashing.
    The native adapter writes r before copying the challenge message, preserving
    C's behavior when output and message storage overlap. -/
private structure SigningState where
  secret : Scalar
  nonce : Scalar
  r : ByteArray
  publicKey : ByteArray
  valid : UInt64

@[export secp_lean_schnorr_start]
private def signatureStart (view : Context.View) (pair : KeyPair) (nonce : ByteArray)
    (status : UInt8) : SigningState :=
  let point := pair.publicKey.point
  let secret := Scalar.select (point.y.l0 &&& 1) pair.secret.scalar pair.secret.scalar.neg
  let publicKey := point.x.toWords.toBE
  let nonce := Scalar.ofWords (Words.readBE nonce)
  let valid := ((1 : UInt64) ^^^ Word.zeroBit status.toUInt64) &&&
    ((1 : UInt64) ^^^ nonce.equalBit Scalar.zero)
  let nonce := Scalar.select valid Scalar.one nonce
  let rPoint := (view.multiply nonce).normalize
  let adjusted := Scalar.select (rPoint.y.l0 &&& 1) nonce nonce.neg
  ⟨secret,adjusted,rPoint.x.toWords.toBE,publicKey,valid⟩

@[export secp_lean_schnorr_point]
private def signaturePoint (state : SigningState) : ByteArray := state.r

@[export secp_lean_schnorr_finish]
private def signatureFinish (state : SigningState) (message : ByteArray) : Option ByteArray :=
  let e := challenge state.r state.publicKey message
  let s := state.nonce.add (e.mul state.secret)
  let signature := state.r ++ s.toWords.toBE
  if state.valid == 1 then some signature else none

/-- Pure composition for the source bridge proof. Native C must perform its
    intervening output store before supplying the challenge message to finish. -/
private def signatureSign (view : Context.View) (pair : KeyPair) (message nonce : ByteArray)
    (status : UInt8) : Option ByteArray :=
  signatureFinish (signatureStart view pair nonce status) message

@[export secp_lean_schnorr_verify]
private def signatureVerify (key : XOnlyPublicKey) (message signature : ByteArray) : UInt8 :=
  (verifyKey key message signature).toUInt8

/-- FR0 (C ABI): verify a candidate signature against the keypair object's STORED public key, the same check as the
    Lean `checkedSig`. The C caller passes the FR1-checked keypair object. -/
@[export secp_lean_schnorr_verify_keypair]
private def signatureVerifyKeyPair (pair : KeyPair) (message signature : ByteArray) : UInt8 :=
  (verifyKey pair.toXOnly message signature).toUInt8

@[export secp_lean_nonce_bip340]
private def nonceFunction (message secret publicKey algorithm auxiliary : ByteArray) : ByteArray :=
  (nonceBIP340 message secret publicKey algorithm (some auxiliary)).nonce.toBE

end Secp256k1.Schnorr.Native
