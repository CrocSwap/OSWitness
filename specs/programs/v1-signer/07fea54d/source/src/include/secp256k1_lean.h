#ifndef SECP256K1_LEAN_H
#define SECP256K1_LEAN_H

#include <stddef.h>
#include <stdint.h>

/* Core keys/signatures/ECDH/recovery/ElligatorSwift/extrakeys native ABI. The remaining
 * optional entry points are still being adapted. Opaque objects belong to this
 * implementation; exchange serialized keys with other implementations.
 * Define the same prefix when building the library and including this header
 * to link an independent reference implementation in the same process. */
#ifndef SECP256K1_LEAN_PREFIX
#define SECP256K1_LEAN_PREFIX secp256k1_
#endif
#define SECP256K1_LEAN_CAT_(a, b) a##b
#define SECP256K1_LEAN_CAT(a, b) SECP256K1_LEAN_CAT_(a, b)
#define SECP256K1_LEAN_NAME(name) SECP256K1_LEAN_CAT(SECP256K1_LEAN_PREFIX, name)
#ifndef SECP256K1_LEAN_API
#if defined(__GNUC__) || defined(__clang__)
#define SECP256K1_LEAN_API __attribute__((visibility("default")))
#else
#define SECP256K1_LEAN_API
#endif
#endif

#ifndef SECP256K1_CONTEXT_NONE
#define SECP256K1_CONTEXT_NONE 1u
#define SECP256K1_CONTEXT_VERIFY 257u
#define SECP256K1_CONTEXT_SIGN 513u
#define SECP256K1_CONTEXT_DECLASSIFY 1025u
#endif
#ifndef SECP256K1_EC_COMPRESSED
#define SECP256K1_EC_COMPRESSED 258u
#define SECP256K1_EC_UNCOMPRESSED 2u
#endif

#ifdef __cplusplus
extern "C" {
#endif

typedef struct SECP256K1_LEAN_NAME(context_struct) SECP256K1_LEAN_NAME(context);
typedef struct { unsigned char data[64]; } SECP256K1_LEAN_NAME(pubkey);
typedef struct { unsigned char data[64]; } SECP256K1_LEAN_NAME(xonly_pubkey);
typedef struct { unsigned char data[96]; } SECP256K1_LEAN_NAME(keypair);
typedef struct { unsigned char data[64]; } SECP256K1_LEAN_NAME(ecdsa_signature);
typedef struct { unsigned char data[65]; } SECP256K1_LEAN_NAME(ecdsa_recoverable_signature);
typedef struct { unsigned char data[197]; } SECP256K1_LEAN_NAME(musig_keyagg_cache);
typedef struct { unsigned char data[132]; } SECP256K1_LEAN_NAME(musig_secnonce);
typedef struct { unsigned char data[132]; } SECP256K1_LEAN_NAME(musig_pubnonce);
typedef struct { unsigned char data[132]; } SECP256K1_LEAN_NAME(musig_aggnonce);
typedef struct { unsigned char data[133]; } SECP256K1_LEAN_NAME(musig_session);
typedef struct { unsigned char data[36]; } SECP256K1_LEAN_NAME(musig_partial_sig);
typedef int (*SECP256K1_LEAN_NAME(nonce_function))(unsigned char *, const unsigned char *,
    const unsigned char *, const unsigned char *, void *, unsigned int);
typedef int (*SECP256K1_LEAN_NAME(nonce_function_hardened))(unsigned char *, const unsigned char *, size_t,
    const unsigned char *, const unsigned char *, const unsigned char *, size_t, void *);
typedef int (*SECP256K1_LEAN_NAME(ecdh_hash_function))(unsigned char *, const unsigned char *, const unsigned char *, void *);
typedef int (*SECP256K1_LEAN_NAME(ellswift_xdh_hash_function))(unsigned char *, const unsigned char *,
    const unsigned char *, const unsigned char *, void *);
typedef struct SECP256K1_LEAN_NAME(schnorrsig_extraparams) {
    unsigned char magic[4];
    SECP256K1_LEAN_NAME(nonce_function_hardened) noncefp;
    void *ndata;
} SECP256K1_LEAN_NAME(schnorrsig_extraparams);
#ifndef SECP256K1_SCHNORRSIG_EXTRAPARAMS_MAGIC
#define SECP256K1_SCHNORRSIG_EXTRAPARAMS_MAGIC { 0xda, 0x6f, 0xb3, 0x8c }
#define SECP256K1_SCHNORRSIG_EXTRAPARAMS_INIT { SECP256K1_SCHNORRSIG_EXTRAPARAMS_MAGIC, NULL, NULL }
#endif

SECP256K1_LEAN_API extern const SECP256K1_LEAN_NAME(context) * const SECP256K1_LEAN_NAME(context_static);
SECP256K1_LEAN_API extern const SECP256K1_LEAN_NAME(context) * const SECP256K1_LEAN_NAME(context_no_precomp);
SECP256K1_LEAN_API void SECP256K1_LEAN_NAME(selftest)(void);
SECP256K1_LEAN_API SECP256K1_LEAN_NAME(context) *SECP256K1_LEAN_NAME(context_create)(unsigned int flags);
SECP256K1_LEAN_API SECP256K1_LEAN_NAME(context) *SECP256K1_LEAN_NAME(context_clone)(const SECP256K1_LEAN_NAME(context) *ctx);
SECP256K1_LEAN_API void SECP256K1_LEAN_NAME(context_destroy)(SECP256K1_LEAN_NAME(context) *ctx);

/* Caller storage must be suitably aligned for any object and at least the
 * reported size. These lifecycle calls never allocate/free or enter Lean.
 * Destroy preallocated contexts with preallocated_destroy, not destroy. */
SECP256K1_LEAN_API size_t SECP256K1_LEAN_NAME(context_preallocated_size)(unsigned int flags);
SECP256K1_LEAN_API size_t SECP256K1_LEAN_NAME(context_preallocated_clone_size)(const SECP256K1_LEAN_NAME(context) *ctx);
SECP256K1_LEAN_API SECP256K1_LEAN_NAME(context) *SECP256K1_LEAN_NAME(context_preallocated_create)(void *prealloc, unsigned int flags);
SECP256K1_LEAN_API SECP256K1_LEAN_NAME(context) *SECP256K1_LEAN_NAME(context_preallocated_clone)(const SECP256K1_LEAN_NAME(context) *ctx, void *prealloc);
SECP256K1_LEAN_API void SECP256K1_LEAN_NAME(context_preallocated_destroy)(SECP256K1_LEAN_NAME(context) *ctx);

SECP256K1_LEAN_API void SECP256K1_LEAN_NAME(context_set_illegal_callback)(SECP256K1_LEAN_NAME(context) *ctx,
    void (*fun)(const char *, void *), const void *data);
SECP256K1_LEAN_API void SECP256K1_LEAN_NAME(context_set_error_callback)(SECP256K1_LEAN_NAME(context) *ctx,
    void (*fun)(const char *, void *), const void *data);
SECP256K1_LEAN_API int SECP256K1_LEAN_NAME(context_randomize)(SECP256K1_LEAN_NAME(context) *ctx, const unsigned char *seed32);
SECP256K1_LEAN_API int SECP256K1_LEAN_NAME(ec_pubkey_create)(const SECP256K1_LEAN_NAME(context) *ctx,
    SECP256K1_LEAN_NAME(pubkey) *pubkey, const unsigned char *seckey);
SECP256K1_LEAN_API int SECP256K1_LEAN_NAME(ec_pubkey_serialize)(const SECP256K1_LEAN_NAME(context) *ctx,
    unsigned char *output, size_t *outputlen, const SECP256K1_LEAN_NAME(pubkey) *pubkey, unsigned int flags);
SECP256K1_LEAN_API int SECP256K1_LEAN_NAME(ec_pubkey_parse)(const SECP256K1_LEAN_NAME(context) *ctx,
    SECP256K1_LEAN_NAME(pubkey) *pubkey, const unsigned char *input, size_t inputlen);
SECP256K1_LEAN_API int SECP256K1_LEAN_NAME(ec_pubkey_cmp)(const SECP256K1_LEAN_NAME(context) *ctx,
    const SECP256K1_LEAN_NAME(pubkey) *a, const SECP256K1_LEAN_NAME(pubkey) *b);
SECP256K1_LEAN_API int SECP256K1_LEAN_NAME(ec_pubkey_sort)(const SECP256K1_LEAN_NAME(context) *ctx,
    const SECP256K1_LEAN_NAME(pubkey) **keys, size_t count);
SECP256K1_LEAN_API int SECP256K1_LEAN_NAME(ec_pubkey_negate)(const SECP256K1_LEAN_NAME(context) *ctx, SECP256K1_LEAN_NAME(pubkey) *pubkey);
SECP256K1_LEAN_API int SECP256K1_LEAN_NAME(ec_pubkey_tweak_add)(const SECP256K1_LEAN_NAME(context) *ctx,
    SECP256K1_LEAN_NAME(pubkey) *pubkey, const unsigned char *tweak32);
SECP256K1_LEAN_API int SECP256K1_LEAN_NAME(ec_pubkey_tweak_mul)(const SECP256K1_LEAN_NAME(context) *ctx,
    SECP256K1_LEAN_NAME(pubkey) *pubkey, const unsigned char *tweak32);
SECP256K1_LEAN_API int SECP256K1_LEAN_NAME(ec_pubkey_combine)(const SECP256K1_LEAN_NAME(context) *ctx,
    SECP256K1_LEAN_NAME(pubkey) *output, const SECP256K1_LEAN_NAME(pubkey) * const *keys, size_t count);
SECP256K1_LEAN_API int SECP256K1_LEAN_NAME(ec_seckey_verify)(const SECP256K1_LEAN_NAME(context) *ctx, const unsigned char *seckey);
SECP256K1_LEAN_API int SECP256K1_LEAN_NAME(ec_seckey_negate)(const SECP256K1_LEAN_NAME(context) *ctx, unsigned char *seckey);
SECP256K1_LEAN_API int SECP256K1_LEAN_NAME(ec_seckey_tweak_add)(const SECP256K1_LEAN_NAME(context) *ctx,
    unsigned char *seckey, const unsigned char *tweak32);
SECP256K1_LEAN_API int SECP256K1_LEAN_NAME(ec_seckey_tweak_mul)(const SECP256K1_LEAN_NAME(context) *ctx,
    unsigned char *seckey, const unsigned char *tweak32);
SECP256K1_LEAN_API int SECP256K1_LEAN_NAME(xonly_pubkey_parse)(const SECP256K1_LEAN_NAME(context) *ctx,
    SECP256K1_LEAN_NAME(xonly_pubkey) *pubkey, const unsigned char *input32);
SECP256K1_LEAN_API int SECP256K1_LEAN_NAME(xonly_pubkey_serialize)(const SECP256K1_LEAN_NAME(context) *ctx,
    unsigned char *output32, const SECP256K1_LEAN_NAME(xonly_pubkey) *pubkey);
SECP256K1_LEAN_API int SECP256K1_LEAN_NAME(xonly_pubkey_cmp)(const SECP256K1_LEAN_NAME(context) *ctx,
    const SECP256K1_LEAN_NAME(xonly_pubkey) *a, const SECP256K1_LEAN_NAME(xonly_pubkey) *b);
SECP256K1_LEAN_API int SECP256K1_LEAN_NAME(xonly_pubkey_from_pubkey)(const SECP256K1_LEAN_NAME(context) *ctx,
    SECP256K1_LEAN_NAME(xonly_pubkey) *output, int *parity, const SECP256K1_LEAN_NAME(pubkey) *pubkey);
SECP256K1_LEAN_API int SECP256K1_LEAN_NAME(xonly_pubkey_tweak_add)(const SECP256K1_LEAN_NAME(context) *ctx,
    SECP256K1_LEAN_NAME(pubkey) *output, const SECP256K1_LEAN_NAME(xonly_pubkey) *pubkey, const unsigned char *tweak32);
SECP256K1_LEAN_API int SECP256K1_LEAN_NAME(xonly_pubkey_tweak_add_check)(const SECP256K1_LEAN_NAME(context) *ctx,
    const unsigned char *expected32, int parity, const SECP256K1_LEAN_NAME(xonly_pubkey) *pubkey, const unsigned char *tweak32);
SECP256K1_LEAN_API int SECP256K1_LEAN_NAME(keypair_create)(const SECP256K1_LEAN_NAME(context) *ctx,
    SECP256K1_LEAN_NAME(keypair) *keypair, const unsigned char *seckey32);
SECP256K1_LEAN_API int SECP256K1_LEAN_NAME(keypair_sec)(const SECP256K1_LEAN_NAME(context) *ctx,
    unsigned char *output32, const SECP256K1_LEAN_NAME(keypair) *keypair);
SECP256K1_LEAN_API int SECP256K1_LEAN_NAME(keypair_pub)(const SECP256K1_LEAN_NAME(context) *ctx,
    SECP256K1_LEAN_NAME(pubkey) *output, const SECP256K1_LEAN_NAME(keypair) *keypair);
SECP256K1_LEAN_API int SECP256K1_LEAN_NAME(keypair_xonly_pub)(const SECP256K1_LEAN_NAME(context) *ctx,
    SECP256K1_LEAN_NAME(xonly_pubkey) *output, int *parity, const SECP256K1_LEAN_NAME(keypair) *keypair);
SECP256K1_LEAN_API int SECP256K1_LEAN_NAME(keypair_xonly_tweak_add)(const SECP256K1_LEAN_NAME(context) *ctx,
    SECP256K1_LEAN_NAME(keypair) *keypair, const unsigned char *tweak32);
SECP256K1_LEAN_API int SECP256K1_LEAN_NAME(tagged_sha256)(const SECP256K1_LEAN_NAME(context) *ctx,
    unsigned char *output32, const unsigned char *tag, size_t taglen, const unsigned char *msg, size_t msglen);

/* Opaque ECDSA signatures store canonical big-endian r||s in this build.
 * They can represent zero/high-s scalars; verification rejects those values. */
SECP256K1_LEAN_API int SECP256K1_LEAN_NAME(ecdsa_signature_parse_compact)(const SECP256K1_LEAN_NAME(context) *ctx,
    SECP256K1_LEAN_NAME(ecdsa_signature) *signature, const unsigned char *input64);
SECP256K1_LEAN_API int SECP256K1_LEAN_NAME(ecdsa_signature_parse_der)(const SECP256K1_LEAN_NAME(context) *ctx,
    SECP256K1_LEAN_NAME(ecdsa_signature) *signature, const unsigned char *input, size_t inputlen);
SECP256K1_LEAN_API int SECP256K1_LEAN_NAME(ecdsa_signature_serialize_compact)(const SECP256K1_LEAN_NAME(context) *ctx,
    unsigned char *output64, const SECP256K1_LEAN_NAME(ecdsa_signature) *signature);
SECP256K1_LEAN_API int SECP256K1_LEAN_NAME(ecdsa_signature_serialize_der)(const SECP256K1_LEAN_NAME(context) *ctx,
    unsigned char *output, size_t *outputlen, const SECP256K1_LEAN_NAME(ecdsa_signature) *signature);
SECP256K1_LEAN_API int SECP256K1_LEAN_NAME(ecdsa_signature_normalize)(const SECP256K1_LEAN_NAME(context) *ctx,
    SECP256K1_LEAN_NAME(ecdsa_signature) *output, const SECP256K1_LEAN_NAME(ecdsa_signature) *input);
SECP256K1_LEAN_API int SECP256K1_LEAN_NAME(ecdsa_verify)(const SECP256K1_LEAN_NAME(context) *ctx,
    const SECP256K1_LEAN_NAME(ecdsa_signature) *signature, const unsigned char *message32, const SECP256K1_LEAN_NAME(pubkey) *public_key);
SECP256K1_LEAN_API int SECP256K1_LEAN_NAME(ecdsa_sign)(const SECP256K1_LEAN_NAME(context) *ctx,
    SECP256K1_LEAN_NAME(ecdsa_signature) *signature, const unsigned char *message32, const unsigned char *secret32,
    SECP256K1_LEAN_NAME(nonce_function) noncefp, const void *ndata);
SECP256K1_LEAN_API extern const SECP256K1_LEAN_NAME(nonce_function) SECP256K1_LEAN_NAME(nonce_function_rfc6979);
SECP256K1_LEAN_API extern const SECP256K1_LEAN_NAME(nonce_function) SECP256K1_LEAN_NAME(nonce_function_default);
SECP256K1_LEAN_API extern const SECP256K1_LEAN_NAME(nonce_function_hardened) SECP256K1_LEAN_NAME(nonce_function_bip340);
SECP256K1_LEAN_API int SECP256K1_LEAN_NAME(schnorrsig_sign32)(const SECP256K1_LEAN_NAME(context) *ctx,
    unsigned char *signature64, const unsigned char *message32, const SECP256K1_LEAN_NAME(keypair) *keypair, const unsigned char *auxiliary32);
SECP256K1_LEAN_API int SECP256K1_LEAN_NAME(schnorrsig_sign)(const SECP256K1_LEAN_NAME(context) *ctx,
    unsigned char *signature64, const unsigned char *message32, const SECP256K1_LEAN_NAME(keypair) *keypair, const unsigned char *auxiliary32);
SECP256K1_LEAN_API int SECP256K1_LEAN_NAME(schnorrsig_sign_custom)(const SECP256K1_LEAN_NAME(context) *ctx,
    unsigned char *signature64, const unsigned char *message, size_t messagelen, const SECP256K1_LEAN_NAME(keypair) *keypair,
    SECP256K1_LEAN_NAME(schnorrsig_extraparams) *extraparams);
SECP256K1_LEAN_API int SECP256K1_LEAN_NAME(schnorrsig_verify)(const SECP256K1_LEAN_NAME(context) *ctx,
    const unsigned char *signature64, const unsigned char *message, size_t messagelen, const SECP256K1_LEAN_NAME(xonly_pubkey) *public_key);
SECP256K1_LEAN_API extern const SECP256K1_LEAN_NAME(ecdh_hash_function) SECP256K1_LEAN_NAME(ecdh_hash_function_sha256);
SECP256K1_LEAN_API extern const SECP256K1_LEAN_NAME(ecdh_hash_function) SECP256K1_LEAN_NAME(ecdh_hash_function_default);
SECP256K1_LEAN_API int SECP256K1_LEAN_NAME(ecdh)(const SECP256K1_LEAN_NAME(context) *ctx,
    unsigned char *output, const SECP256K1_LEAN_NAME(pubkey) *point, const unsigned char *scalar32,
    SECP256K1_LEAN_NAME(ecdh_hash_function) hashfp, void *data);

/* Recovery objects store canonical r||s plus one recovery-id byte. */
SECP256K1_LEAN_API int SECP256K1_LEAN_NAME(ecdsa_recoverable_signature_parse_compact)(const SECP256K1_LEAN_NAME(context) *ctx,
    SECP256K1_LEAN_NAME(ecdsa_recoverable_signature) *signature, const unsigned char *input64, int recovery_id);
SECP256K1_LEAN_API int SECP256K1_LEAN_NAME(ecdsa_recoverable_signature_serialize_compact)(const SECP256K1_LEAN_NAME(context) *ctx,
    unsigned char *output64, int *recovery_id, const SECP256K1_LEAN_NAME(ecdsa_recoverable_signature) *signature);
SECP256K1_LEAN_API int SECP256K1_LEAN_NAME(ecdsa_recoverable_signature_convert)(const SECP256K1_LEAN_NAME(context) *ctx,
    SECP256K1_LEAN_NAME(ecdsa_signature) *output, const SECP256K1_LEAN_NAME(ecdsa_recoverable_signature) *input);
SECP256K1_LEAN_API int SECP256K1_LEAN_NAME(ecdsa_sign_recoverable)(const SECP256K1_LEAN_NAME(context) *ctx,
    SECP256K1_LEAN_NAME(ecdsa_recoverable_signature) *signature, const unsigned char *message32, const unsigned char *secret32,
    SECP256K1_LEAN_NAME(nonce_function) noncefp, const void *ndata);
SECP256K1_LEAN_API int SECP256K1_LEAN_NAME(ecdsa_recover)(const SECP256K1_LEAN_NAME(context) *ctx,
    SECP256K1_LEAN_NAME(pubkey) *public_key, const SECP256K1_LEAN_NAME(ecdsa_recoverable_signature) *signature, const unsigned char *message32);

SECP256K1_LEAN_API extern const SECP256K1_LEAN_NAME(ellswift_xdh_hash_function) SECP256K1_LEAN_NAME(ellswift_xdh_hash_function_prefix);
SECP256K1_LEAN_API extern const SECP256K1_LEAN_NAME(ellswift_xdh_hash_function) SECP256K1_LEAN_NAME(ellswift_xdh_hash_function_bip324);
SECP256K1_LEAN_API int SECP256K1_LEAN_NAME(ellswift_encode)(const SECP256K1_LEAN_NAME(context) *ctx,
    unsigned char *ell64, const SECP256K1_LEAN_NAME(pubkey) *public_key, const unsigned char *randomness32);
SECP256K1_LEAN_API int SECP256K1_LEAN_NAME(ellswift_decode)(const SECP256K1_LEAN_NAME(context) *ctx,
    SECP256K1_LEAN_NAME(pubkey) *public_key, const unsigned char *ell64);
SECP256K1_LEAN_API int SECP256K1_LEAN_NAME(ellswift_create)(const SECP256K1_LEAN_NAME(context) *ctx,
    unsigned char *ell64, const unsigned char *secret32, const unsigned char *auxiliary32);
SECP256K1_LEAN_API int SECP256K1_LEAN_NAME(ellswift_xdh)(const SECP256K1_LEAN_NAME(context) *ctx,
    unsigned char *output, const unsigned char *ell_a64, const unsigned char *ell_b64, const unsigned char *secret32,
    int party, SECP256K1_LEAN_NAME(ellswift_xdh_hash_function) hashfp, void *data);

/* MuSig opaque storage must be produced by this implementation. A secnonce
 * must never be copied; partial_sign consumes it even on later failure. */
SECP256K1_LEAN_API int SECP256K1_LEAN_NAME(musig_pubnonce_parse)(const SECP256K1_LEAN_NAME(context) *, SECP256K1_LEAN_NAME(musig_pubnonce) *, const unsigned char *);
SECP256K1_LEAN_API int SECP256K1_LEAN_NAME(musig_pubnonce_serialize)(const SECP256K1_LEAN_NAME(context) *, unsigned char *, const SECP256K1_LEAN_NAME(musig_pubnonce) *);
SECP256K1_LEAN_API int SECP256K1_LEAN_NAME(musig_aggnonce_parse)(const SECP256K1_LEAN_NAME(context) *, SECP256K1_LEAN_NAME(musig_aggnonce) *, const unsigned char *);
SECP256K1_LEAN_API int SECP256K1_LEAN_NAME(musig_aggnonce_serialize)(const SECP256K1_LEAN_NAME(context) *, unsigned char *, const SECP256K1_LEAN_NAME(musig_aggnonce) *);
SECP256K1_LEAN_API int SECP256K1_LEAN_NAME(musig_partial_sig_parse)(const SECP256K1_LEAN_NAME(context) *, SECP256K1_LEAN_NAME(musig_partial_sig) *, const unsigned char *);
SECP256K1_LEAN_API int SECP256K1_LEAN_NAME(musig_partial_sig_serialize)(const SECP256K1_LEAN_NAME(context) *, unsigned char *, const SECP256K1_LEAN_NAME(musig_partial_sig) *);
SECP256K1_LEAN_API int SECP256K1_LEAN_NAME(musig_pubkey_agg)(const SECP256K1_LEAN_NAME(context) *, SECP256K1_LEAN_NAME(xonly_pubkey) *, SECP256K1_LEAN_NAME(musig_keyagg_cache) *, const SECP256K1_LEAN_NAME(pubkey) * const *, size_t);
SECP256K1_LEAN_API int SECP256K1_LEAN_NAME(musig_pubkey_get)(const SECP256K1_LEAN_NAME(context) *, SECP256K1_LEAN_NAME(pubkey) *, const SECP256K1_LEAN_NAME(musig_keyagg_cache) *);
SECP256K1_LEAN_API int SECP256K1_LEAN_NAME(musig_pubkey_ec_tweak_add)(const SECP256K1_LEAN_NAME(context) *, SECP256K1_LEAN_NAME(pubkey) *, SECP256K1_LEAN_NAME(musig_keyagg_cache) *, const unsigned char *);
SECP256K1_LEAN_API int SECP256K1_LEAN_NAME(musig_pubkey_xonly_tweak_add)(const SECP256K1_LEAN_NAME(context) *, SECP256K1_LEAN_NAME(pubkey) *, SECP256K1_LEAN_NAME(musig_keyagg_cache) *, const unsigned char *);
SECP256K1_LEAN_API int SECP256K1_LEAN_NAME(musig_nonce_gen)(const SECP256K1_LEAN_NAME(context) *, SECP256K1_LEAN_NAME(musig_secnonce) *, SECP256K1_LEAN_NAME(musig_pubnonce) *, unsigned char *, const unsigned char *, const SECP256K1_LEAN_NAME(pubkey) *, const unsigned char *, const SECP256K1_LEAN_NAME(musig_keyagg_cache) *, const unsigned char *);
SECP256K1_LEAN_API int SECP256K1_LEAN_NAME(musig_nonce_gen_counter)(const SECP256K1_LEAN_NAME(context) *, SECP256K1_LEAN_NAME(musig_secnonce) *, SECP256K1_LEAN_NAME(musig_pubnonce) *, uint64_t, const SECP256K1_LEAN_NAME(keypair) *, const unsigned char *, const SECP256K1_LEAN_NAME(musig_keyagg_cache) *, const unsigned char *);
SECP256K1_LEAN_API int SECP256K1_LEAN_NAME(musig_nonce_agg)(const SECP256K1_LEAN_NAME(context) *, SECP256K1_LEAN_NAME(musig_aggnonce) *, const SECP256K1_LEAN_NAME(musig_pubnonce) * const *, size_t);
SECP256K1_LEAN_API int SECP256K1_LEAN_NAME(musig_nonce_process)(const SECP256K1_LEAN_NAME(context) *, SECP256K1_LEAN_NAME(musig_session) *, const SECP256K1_LEAN_NAME(musig_aggnonce) *, const unsigned char *, const SECP256K1_LEAN_NAME(musig_keyagg_cache) *);
SECP256K1_LEAN_API int SECP256K1_LEAN_NAME(musig_partial_sign)(const SECP256K1_LEAN_NAME(context) *, SECP256K1_LEAN_NAME(musig_partial_sig) *, SECP256K1_LEAN_NAME(musig_secnonce) *, const SECP256K1_LEAN_NAME(keypair) *, const SECP256K1_LEAN_NAME(musig_keyagg_cache) *, const SECP256K1_LEAN_NAME(musig_session) *);
SECP256K1_LEAN_API int SECP256K1_LEAN_NAME(musig_partial_sig_verify)(const SECP256K1_LEAN_NAME(context) *, const SECP256K1_LEAN_NAME(musig_partial_sig) *, const SECP256K1_LEAN_NAME(musig_pubnonce) *, const SECP256K1_LEAN_NAME(pubkey) *, const SECP256K1_LEAN_NAME(musig_keyagg_cache) *, const SECP256K1_LEAN_NAME(musig_session) *);
SECP256K1_LEAN_API int SECP256K1_LEAN_NAME(musig_partial_sig_agg)(const SECP256K1_LEAN_NAME(context) *, unsigned char *, const SECP256K1_LEAN_NAME(musig_session) *, const SECP256K1_LEAN_NAME(musig_partial_sig) * const *, size_t);

/* Embedding extension, distinct from the upstream ABI. Standalone builds
 * initialize once at load time or on the first earlier arithmetic call.
 * Preallocated lifecycle calls need no Lean initialization and do not allocate.
 * SECP256K1_LEAN_EXTERNAL_RUNTIME builds instead
 * require the host to initialize Lean and call this once on its initialization
 * thread before ending module initialization or using arithmetic APIs. In that
 * build, the host also owns Lean registration/finalization of calling threads.
 * Do not initialize a standalone build inside an already initialized Lean host. */
SECP256K1_LEAN_API int SECP256K1_LEAN_NAME(lean_initialize_after_runtime)(void);

#ifdef __cplusplus
}
#endif
#endif
