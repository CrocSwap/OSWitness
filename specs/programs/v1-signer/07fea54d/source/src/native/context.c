/* Native ABI glue only. All elliptic-curve/scalar/field arithmetic is Lean.
 * Preallocated lifecycle paths use only native caller storage and cached bytes;
 * they contain no Lean references, runtime registration, or allocation calls. */
#include "secp256k1_lean.h"
#include "context_default.h"
#include <lean/lean.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifndef SECP256K1_LEAN_EXTERNAL_RUNTIME
#include <pthread.h>
#endif

#define API(name) SECP256K1_LEAN_NAME(name)
typedef API(context) context;
typedef API(pubkey) pubkey;
typedef API(xonly_pubkey) xonly_pubkey;
typedef API(keypair) keypair;
typedef struct { void (*fn)(const char *, void *); const void *data; } callback;

#ifndef SECP256K1_LEAN_MALLOC
#define SECP256K1_LEAN_MALLOC malloc
#endif
#ifndef SECP256K1_LEAN_FREE
#define SECP256K1_LEAN_FREE free
#endif
/* Allocator substitution is for build-time testing/embedding, never a runtime
 * secret-dependent allocator selection. It covers the glue's native contexts. */

struct API(context_struct) {
    unsigned char payload[200];
    callback illegal_callback;
    callback error_callback;
    int built;
};

#ifdef USE_EXTERNAL_DEFAULT_CALLBACKS
extern void API(default_illegal_callback_fn)(const char *, void *);
extern void API(default_error_callback_fn)(const char *, void *);
#else
static void API(default_illegal_callback_fn)(const char *message, void *data) {
    (void)data;
    fprintf(stderr, "[libsecp256k1-lean] illegal argument: %s\n", message);
    abort();
}
static void API(default_error_callback_fn)(const char *message, void *data) {
    (void)data;
    fprintf(stderr, "[libsecp256k1-lean] internal consistency check failed: %s\n", message);
    abort();
}
#endif
static const callback default_illegal = { API(default_illegal_callback_fn), NULL };
static const callback default_error = { API(default_error_callback_fn), NULL };
static const context static_context = {
    {0}, {API(default_illegal_callback_fn), NULL}, {API(default_error_callback_fn), NULL}, 0
};
const context * const API(context_static) = &static_context;
const context * const API(context_no_precomp) = &static_context;
static int initialized;
static void call(const callback *cb, const char *message) { cb->fn(message, (void *)cb->data); }
static int illegal(const context *ctx, const char *message) {
    call(ctx ? &ctx->illegal_callback : &default_illegal, message);
    return 0;
}
static int internal_error(const context *ctx, const char *message) {
    call(ctx ? &ctx->error_callback : &default_error, message);
    return 0;
}
static void clear_bytes(void *ptr, size_t size) {
    volatile unsigned char *p = ptr;
    while (size--) *p++ = 0;
}
static lean_object *bytes(const unsigned char *data, size_t size) {
    lean_object *result = lean_alloc_sarray(1, size, size);
    if (size) memcpy(lean_sarray_cptr(result), data, size);
    return result;
}

extern lean_object *initialize_secp256k1_Secp256k1(uint8_t);
extern lean_object *secp_lean_context_payload_default(lean_object *);
extern lean_object *secp_lean_context_payload_randomize(lean_object *, lean_object *, uint8_t);
extern lean_object *secp_lean_context_payload_public_key(lean_object *, lean_object *);

#ifndef SECP256K1_LEAN_EXTERNAL_RUNTIME
extern void lean_initialize_runtime_module(void);
extern void lean_initialize_thread(void);
extern void lean_finalize_thread(void);
static pthread_key_t runtime_thread;
static pthread_once_t runtime_once = PTHREAD_ONCE_INIT;
static void bootstrap_standalone(void);
static int ensure_runtime(const context *ctx) {
    if (pthread_once(&runtime_once, bootstrap_standalone))
        return internal_error(ctx, "Lean runtime initialization failed");
    return 1;
}
static void finalize_thread(void *marker) { if (marker) lean_finalize_thread(); }
static int enter_runtime(const context *ctx) {
    if (!ensure_runtime(ctx)) return 0;
    if (!pthread_getspecific(runtime_thread)) {
        lean_initialize_thread();
        if (pthread_setspecific(runtime_thread, (void *)(uintptr_t)1)) {
            lean_finalize_thread();
            return internal_error(ctx, "Lean thread registration failed");
        }
    }
    return 1;
}
#else
static int enter_runtime(const context *ctx) {
    return initialized || internal_error(ctx, "Lean runtime not initialized");
}
#endif

/* Runtime bootstrap checks the compiled default against the Lean export and
 * performs the cryptographic known-answer test before any arithmetic output.
 * Preallocated lifecycle is a native copy/clear operation and never bootstraps
 * Lean. Hosts embedding Lean select the explicit external-runtime build. */
int API(lean_initialize_after_runtime)(void) {
    static const unsigned char generator[64] = {
        0x79,0xbe,0x66,0x7e,0xf9,0xdc,0xbb,0xac,0x55,0xa0,0x62,0x95,0xce,0x87,0x0b,0x07,
        0x02,0x9b,0xfc,0xdb,0x2d,0xce,0x28,0xd9,0x59,0xf2,0x81,0x5b,0x16,0xf8,0x17,0x98,
        0x48,0x3a,0xda,0x77,0x26,0xa3,0xc4,0x65,0x5d,0xa4,0xfb,0xfc,0x0e,0x11,0x08,0xa8,
        0xfd,0x17,0xb4,0x48,0xa6,0x85,0x54,0x19,0x9c,0x47,0xd0,0x8f,0xfb,0x10,0xd4,0xb8
    };
    unsigned char secret[32] = {0};
    lean_object *init, *payload, *result, *key;
    if (initialized) return 1;
    init = initialize_secp256k1_Secp256k1(1);
    if (lean_io_result_is_error(init)) {
        lean_io_result_show_error(init); lean_dec(init);
        return internal_error(NULL, "Lean module initialization failed");
    }
    lean_dec(init);
    payload = secp_lean_context_payload_default(lean_box(0));
    if (lean_sarray_size(payload) != sizeof(default_payload) ||
        memcmp(lean_sarray_cptr(payload), default_payload, sizeof(default_payload))) {
        lean_dec(payload);
        return internal_error(NULL, "invalid default context payload");
    }
    lean_dec(payload);
    secret[31] = 1;
    result = secp_lean_context_payload_public_key(bytes(default_payload, sizeof(default_payload)), bytes(secret, sizeof(secret)));
    if (lean_is_scalar(result)) { lean_dec(result); return internal_error(NULL, "self test failed"); }
    key = lean_ctor_get(result, 0);
    if (lean_sarray_size(key) != 65 || lean_sarray_cptr(key)[0] != 1 ||
        memcmp(lean_sarray_cptr(key)+1, generator, sizeof(generator))) {
        lean_dec(result); return internal_error(NULL, "self test failed");
    }
    lean_dec(result);
    initialized = 1;
    return 1;
}

#ifndef SECP256K1_LEAN_EXTERNAL_RUNTIME
#if !defined(__GNUC__) && !defined(__clang__)
#error "Standalone initialization currently requires a constructor-capable compiler"
#endif
static void bootstrap_standalone(void) {
#ifdef SECP256K1_LEAN_BOOTSTRAP_HOOK
    SECP256K1_LEAN_BOOTSTRAP_HOOK();
#endif
    if (pthread_key_create(&runtime_thread, finalize_thread)) abort();
    lean_initialize_runtime_module();
    if (pthread_setspecific(runtime_thread, (void *)(uintptr_t)1)) abort();
    if (!API(lean_initialize_after_runtime)()) abort();
    lean_io_mark_end_initialization();
}
__attribute__((constructor)) static void initialize_standalone(void) {
    if (!ensure_runtime(NULL)) abort();
}
#endif

void API(selftest)(void) {
    (void)enter_runtime(NULL);
}

size_t API(context_preallocated_size)(unsigned int flags) {
    if ((flags & 255u) != 1u) { illegal(NULL, "Invalid flags"); return 0; }
    if (flags & 1024u) {
        illegal(NULL, "Declassify flag requires running with memory checking"); return 0;
    }
    return sizeof(context);
}
size_t API(context_preallocated_clone_size)(const context *ctx) {
    if (!ctx || !ctx->built) { illegal(ctx, "secp256k1_context_is_proper(ctx)"); return 0; }
    return sizeof(context);
}
context *API(context_preallocated_create)(void *prealloc, unsigned int flags) {
    if (!API(context_preallocated_size)(flags)) return NULL;
    if (!prealloc) { illegal(NULL, "prealloc != NULL"); return NULL; }
    context *ctx = prealloc;
    memcpy(ctx->payload, default_payload, sizeof(ctx->payload));
    ctx->illegal_callback = default_illegal;
    ctx->error_callback = default_error;
    ctx->built = 1;
    return ctx;
}
context *API(context_preallocated_clone)(const context *ctx, void *prealloc) {
    if (!prealloc) { illegal(ctx, "prealloc != NULL"); return NULL; }
    if (!ctx || !ctx->built) { illegal(ctx, "secp256k1_context_is_proper(ctx)"); return NULL; }
    context *result = prealloc;
    *result = *ctx;
    return result;
}
void API(context_preallocated_destroy)(context *ctx) {
    if (!ctx) return;
    if (!ctx->built) { illegal(ctx, "ctx == NULL || secp256k1_context_is_proper(ctx)"); return; }
    clear_bytes(ctx->payload, sizeof(ctx->payload));
    ctx->built = 0;
}
context *API(context_create)(unsigned int flags) {
    size_t size = API(context_preallocated_size)(flags);
    context *ctx;
    if (!size) return NULL;
    ctx = SECP256K1_LEAN_MALLOC(size);
    if (!ctx) { internal_error(NULL, "Out of memory"); return NULL; }
    if (!API(context_preallocated_create)(ctx, flags)) { SECP256K1_LEAN_FREE(ctx); return NULL; }
    return ctx;
}
context *API(context_clone)(const context *ctx) {
    size_t size = API(context_preallocated_clone_size)(ctx);
    context *result;
    if (!size) return NULL;
    result = SECP256K1_LEAN_MALLOC(size);
    if (!result) { internal_error(ctx, "Out of memory"); return NULL; }
    return API(context_preallocated_clone)(ctx, result);
}
void API(context_destroy)(context *ctx) {
    if (!ctx) return;
    if (!ctx->built) { illegal(ctx, "ctx == NULL || secp256k1_context_is_proper(ctx)"); return; }
    API(context_preallocated_destroy)(ctx);
    SECP256K1_LEAN_FREE(ctx);
}
void API(context_set_illegal_callback)(context *ctx, void (*fun)(const char *, void *), const void *data) {
    if (ctx == &static_context) { illegal(ctx, "ctx != secp256k1_context_static"); return; }
    if (!ctx) { illegal(NULL, "ctx != NULL"); return; }
    ctx->illegal_callback.fn = fun ? fun : API(default_illegal_callback_fn);
    ctx->illegal_callback.data = data;
}
void API(context_set_error_callback)(context *ctx, void (*fun)(const char *, void *), const void *data) {
    if (ctx == &static_context) { illegal(ctx, "ctx != secp256k1_context_static"); return; }
    if (!ctx) { illegal(NULL, "ctx != NULL"); return; }
    ctx->error_callback.fn = fun ? fun : API(default_error_callback_fn);
    ctx->error_callback.data = data;
}
int API(context_randomize)(context *ctx, const unsigned char *seed32) {
    lean_object *result, *payload;
    if (!ctx || !ctx->built) return illegal(ctx, "secp256k1_context_is_proper(ctx)");
    if (!enter_runtime(ctx)) return 0;
    result = secp_lean_context_payload_randomize(bytes(ctx->payload, sizeof(ctx->payload)),
        bytes(seed32, seed32 ? 32 : 0), seed32 != NULL);
    if (lean_is_scalar(result)) { lean_dec(result); return internal_error(ctx, "context randomization failed"); }
    payload = lean_ctor_get(result, 0);
    if (lean_sarray_size(payload) != sizeof(ctx->payload)) {
        lean_dec(result); return internal_error(ctx, "invalid randomized context payload");
    }
    memcpy(ctx->payload, lean_sarray_cptr(payload), sizeof(ctx->payload));
    lean_dec(result);
    return 1;
}
int API(ec_pubkey_create)(const context *ctx, pubkey *pub, const unsigned char *secret) {
    lean_object *result, *key;
    int valid;
    if (!pub) return illegal(ctx, "pubkey != NULL");
    memset(pub, 0, sizeof(*pub));
    if (!ctx || !ctx->built) return illegal(ctx, "secp256k1_ecmult_gen_context_is_built(&ctx->ecmult_gen_ctx)");
    if (!secret) return illegal(ctx, "seckey != NULL");
    if (!enter_runtime(ctx)) return 0;
    result = secp_lean_context_payload_public_key(bytes(ctx->payload, sizeof(ctx->payload)), bytes(secret, 32));
    if (lean_is_scalar(result)) { lean_dec(result); return internal_error(ctx, "public key creation failed"); }
    key = lean_ctor_get(result, 0);
    if (lean_sarray_size(key) != 65 || lean_sarray_cptr(key)[0] > 1) {
        lean_dec(result); return internal_error(ctx, "invalid public key result");
    }
    valid = lean_sarray_cptr(key)[0];
    /* The validity bit is the API's intentional release, as in upstream. */
    for (size_t i = 0; i < sizeof(pub->data); ++i)
        pub->data[i] = lean_sarray_cptr(key)[i+1] & (unsigned char)(0u-(unsigned)valid);
    lean_dec(result);
    return valid;
}
int API(ec_pubkey_serialize)(const context *ctx, unsigned char *output, size_t *outputlen,
    const pubkey *pub, unsigned int flags) {
    size_t required = (flags & 256u) ? 33u : 65u, len;
    unsigned char x_nonzero = 0;
    if (!outputlen) return illegal(ctx, "outputlen != NULL");
    if (*outputlen < required) return illegal(ctx, "*outputlen >= required");
    len = *outputlen; *outputlen = 0;
    if (!output) return illegal(ctx, "output != NULL");
    memset(output, 0, len);
    if (!pub) return illegal(ctx, "pubkey != NULL");
    if ((flags & 255u) != 2u) return illegal(ctx, "Invalid compression flags");
    for (size_t i = 0; i < 32; ++i) x_nonzero |= pub->data[i];
    if (!x_nonzero) return illegal(ctx, "!secp256k1_fe_is_zero(&ge->x)");
    output[0] = (flags & 256u) ? (unsigned char)(2u | (pub->data[63] & 1u)) : 4u;
    memcpy(output+1, pub->data, required-1);
    *outputlen = required;
    return 1;
}

extern lean_object *secp_lean_public_parse(lean_object *);
extern lean_object *secp_lean_xonly_parse(lean_object *);
extern lean_object *secp_lean_public_negate(lean_object *);
extern lean_object *secp_lean_public_tweak(lean_object *, lean_object *, uint8_t);
extern lean_object *secp_lean_public_combine(lean_object *);
extern lean_object *secp_lean_public_to_xonly(lean_object *);
extern uint8_t secp_lean_secret_verify(lean_object *);
extern lean_object *secp_lean_secret_transform(lean_object *, lean_object *, uint8_t, uint8_t);
extern lean_object *secp_lean_public_sort(lean_object *);
extern lean_object *secp_lean_tagged_sha256(lean_object *, lean_object *);

static int public_live(const context *ctx, const unsigned char *data) {
    unsigned char nonzero=0;
    if (!data) return illegal(ctx, "pubkey != NULL");
    for (size_t i=0; i<32; ++i) nonzero |= data[i];
    return nonzero ? 1 : illegal(ctx, "!secp256k1_fe_is_zero(&ge->x)");
}
static int copy_result(const context *ctx, lean_object *result, unsigned char *out, size_t size) {
    if (lean_sarray_size(result)!=size) {
        lean_dec(result); return internal_error(ctx, "invalid native key bridge result");
    }
    memcpy(out,lean_sarray_cptr(result),size); lean_dec(result); return 1;
}
static int copy_option(const context *ctx, lean_object *result, unsigned char *out, size_t size) {
    if (lean_is_scalar(result)) { lean_dec(result); return 0; }
    lean_object *value=lean_ctor_get(result,0); lean_inc(value); lean_dec(result);
    return copy_result(ctx,value,out,size);
}
static int compare_bytes(const unsigned char *a, const unsigned char *b, size_t size) {
    for(size_t i=0;i<size;++i) { int difference=(int)a[i]-(int)b[i]; if(difference) return difference; }
    return 0;
}
/* TEST-ONLY fault hook (never set in production builds): -DSECP256K1_LEAN_TEST_CORRUPT_SIGNATURE flips one bit of the
 * computed signature after signing and before the FR0 verify, so the verify-before-return path is observable without
 * a hardware fault. Production builds (scripts/build_c_abi.py) never define it. */
#if defined(SECP256K1_LEAN_TEST_CORRUPT_SIGNATURE) && !defined(SECP256K1_LEAN_TEST_BUILD)
#error "SECP256K1_LEAN_TEST_CORRUPT_SIGNATURE is a test-only fault hook; it requires SECP256K1_LEAN_TEST_BUILD and must never reach a release build"
#endif
#ifdef SECP256K1_LEAN_TEST_CORRUPT_SIGNATURE
#define TEST_CORRUPT(buf) ((buf)[1]^=1u)
#else
#define TEST_CORRUPT(buf) ((void)0)
#endif
/* FR1 (fail closed): an owned KeyPair object iff the 96-byte keypair's secret is valid and its stored public part is
 * exactly the canonical x||y encoding of d*G (Lean NativeKeys.keypairObjectChecked); otherwise NULL.
 * The caller has entered the Lean runtime. The unchecked secp_lean_keypair_object is no longer exported or used. */
extern lean_object *secp_lean_keypair_object_checked(lean_object *);
static lean_object *keypair_object_checked(const unsigned char *data) {
    lean_object *result=secp_lean_keypair_object_checked(bytes(data,96)), *pair;
    if (lean_is_scalar(result)) { lean_dec(result); return NULL; }
    pair=lean_ctor_get(result,0); lean_inc(pair); lean_dec(result); return pair;
}
static int keypair_consistent(const context *ctx, const unsigned char *data) {
    lean_object *pair;
    if (!enter_runtime(ctx)) return 0;
    pair=keypair_object_checked(data);
    if (!pair) return 0;
    lean_dec(pair); return 1;
}
int API(ec_pubkey_parse)(const context *ctx,pubkey *pub,const unsigned char *input,size_t size) {
    if(!pub) return illegal(ctx,"pubkey != NULL");
    memset(pub,0,sizeof(*pub));
    if(!input) return illegal(ctx,"input != NULL");
    if(size!=33 && size!=65) return 0;
    if(!enter_runtime(ctx)) return 0;
    return copy_option(ctx,secp_lean_public_parse(bytes(input,size)),pub->data,64);
}
int API(ec_seckey_verify)(const context *ctx,const unsigned char *secret) {
    if(!secret) return illegal(ctx,"seckey != NULL");
    if(!enter_runtime(ctx)) return 0;
    return secp_lean_secret_verify(bytes(secret,32));
}
static int secret_transform(const context *ctx,unsigned char *secret,const unsigned char *tweak,
    uint8_t operation,uint8_t parity) {
    unsigned char result[33]; int valid;
    if(!secret) return illegal(ctx,"seckey != NULL");
    if(operation && !tweak) return illegal(ctx,"tweak32 != NULL");
    if(!enter_runtime(ctx)) return 0;
    if(!copy_result(ctx,secp_lean_secret_transform(bytes(secret,32),bytes(tweak,tweak?32:0),operation,parity),result,33)) return 0;
    valid=result[0];
    if(valid>1) { clear_bytes(result,sizeof(result)); return internal_error(ctx,"invalid secret status"); }
    memcpy(secret,result+1,32); clear_bytes(result,sizeof(result));
    return valid;
}
int API(ec_seckey_negate)(const context *ctx,unsigned char *secret) { return secret_transform(ctx,secret,NULL,0,0); }
int API(ec_seckey_tweak_add)(const context *ctx,unsigned char *secret,const unsigned char *tweak) { return secret_transform(ctx,secret,tweak,1,0); }
int API(ec_seckey_tweak_mul)(const context *ctx,unsigned char *secret,const unsigned char *tweak) { return secret_transform(ctx,secret,tweak,2,0); }
int API(ec_pubkey_negate)(const context *ctx,pubkey *pub) {
    lean_object *input;
    if(!public_live(ctx,pub?pub->data:NULL) || !enter_runtime(ctx)) return 0;
    input=bytes(pub->data,64); memset(pub,0,sizeof(*pub));
    return copy_result(ctx,secp_lean_public_negate(input),pub->data,64);
}
static int public_tweak(const context *ctx,pubkey *pub,const unsigned char *tweak,uint8_t multiply) {
    lean_object *input;
    if(!pub) return illegal(ctx,"pubkey != NULL");
    if(!tweak) return illegal(ctx,"tweak32 != NULL");
    if(!public_live(ctx,pub->data) || !enter_runtime(ctx)) return 0;
    input=bytes(pub->data,64); memset(pub,0,sizeof(*pub));
    return copy_option(ctx,secp_lean_public_tweak(input,bytes(tweak,32),multiply),pub->data,64);
}
int API(ec_pubkey_tweak_add)(const context *ctx,pubkey *pub,const unsigned char *tweak) { return public_tweak(ctx,pub,tweak,0); }
int API(ec_pubkey_tweak_mul)(const context *ctx,pubkey *pub,const unsigned char *tweak) { return public_tweak(ctx,pub,tweak,1); }
int API(ec_pubkey_cmp)(const context *ctx,const pubkey *a,const pubkey *b) {
    unsigned char left[33]={0},right[33]={0}; size_t n=33;
    if(!API(ec_pubkey_serialize)(ctx,left,&n,a,SECP256K1_EC_COMPRESSED)) memset(left,0,33);
    n=33;
    if(!API(ec_pubkey_serialize)(ctx,right,&n,b,SECP256K1_EC_COMPRESSED)) memset(right,0,33);
    return compare_bytes(left,right,33);
}
int API(ec_pubkey_combine)(const context *ctx,pubkey *out,const pubkey * const *keys,size_t count) {
    lean_object *inputs;
    if(!out) return illegal(ctx,"pubnonce != NULL");
    memset(out,0,sizeof(*out));
    if(!count) return illegal(ctx,"n >= 1");
    if(!keys) return illegal(ctx,"pubnonces != NULL");
    if(count>SIZE_MAX/sizeof(void *)) return illegal(ctx,"key array size overflow");
    if(!enter_runtime(ctx)) return 0;
    inputs=lean_alloc_array(0,count);
    for(size_t i=0;i<count;++i) {
        if(!public_live(ctx,keys[i]?keys[i]->data:NULL)) { lean_dec(inputs); return 0; }
        inputs=lean_array_push(inputs,bytes(keys[i]->data,64));
    }
    return copy_option(ctx,secp_lean_public_combine(inputs),out->data,64);
}
int API(ec_pubkey_sort)(const context *ctx,const pubkey **keys,size_t count) {
    lean_object *inputs,*sorted;
    if(!keys) return illegal(ctx,"pubkeys != NULL");
    if(count>SIZE_MAX/sizeof(void *)) return illegal(ctx,"key array size overflow");
    for(size_t i=0;i<count;++i) if(!public_live(ctx,keys[i]?keys[i]->data:NULL)) return 0;
    if(!enter_runtime(ctx)) return 0;
    inputs=lean_alloc_array(0,count);
    for(size_t i=0;i<count;++i) {
        lean_object *entry=lean_alloc_ctor(0,2,0);
        lean_ctor_set(entry,0,lean_box_usize((size_t)(uintptr_t)keys[i]));
        lean_ctor_set(entry,1,bytes(keys[i]->data,64));
        inputs=lean_array_push(inputs,entry);
    }
    sorted=secp_lean_public_sort(inputs);
    if(lean_array_size(sorted)!=count) { lean_dec(sorted); return internal_error(ctx,"invalid public key sort result"); }
    for(size_t i=0;i<count;++i) keys[i]=(const pubkey *)(uintptr_t)lean_unbox_usize(lean_array_get_core(sorted,i));
    lean_dec(sorted); return 1;
}
int API(xonly_pubkey_parse)(const context *ctx,xonly_pubkey *pub,const unsigned char *input) {
    if(!pub) return illegal(ctx,"pubkey != NULL");
    memset(pub,0,sizeof(*pub));
    if(!input) return illegal(ctx,"input32 != NULL");
    if(!enter_runtime(ctx)) return 0;
    return copy_option(ctx,secp_lean_xonly_parse(bytes(input,32)),pub->data,64);
}
int API(xonly_pubkey_serialize)(const context *ctx,unsigned char *out,const xonly_pubkey *pub) {
    if(!out) return illegal(ctx,"output32 != NULL");
    memset(out,0,32);
    if(!public_live(ctx,pub?pub->data:NULL)) return 0;
    memcpy(out,pub->data,32); return 1;
}
int API(xonly_pubkey_cmp)(const context *ctx,const xonly_pubkey *a,const xonly_pubkey *b) {
    unsigned char left[32]={0},right[32]={0};
    if(!API(xonly_pubkey_serialize)(ctx,left,a)) memset(left,0,32);
    if(!API(xonly_pubkey_serialize)(ctx,right,b)) memset(right,0,32);
    return compare_bytes(left,right,32);
}
int API(xonly_pubkey_from_pubkey)(const context *ctx,xonly_pubkey *out,int *parity,const pubkey *pub) {
    unsigned char result[65];
    if(!out) return illegal(ctx,"xonly_pubkey != NULL");
    if(!public_live(ctx,pub?pub->data:NULL) || !enter_runtime(ctx)) return 0;
    if(!copy_result(ctx,secp_lean_public_to_xonly(bytes(pub->data,64)),result,65)) return 0;
    if(parity) *parity=result[0];
    memcpy(out->data,result+1,64); return 1;
}
int API(xonly_pubkey_tweak_add)(const context *ctx,pubkey *out,const xonly_pubkey *pub,const unsigned char *tweak) {
    if(!out) return illegal(ctx,"output_pubkey != NULL");
    memset(out,0,sizeof(*out));
    if(!public_live(ctx,pub?pub->data:NULL)) return 0;
    if(!tweak) return illegal(ctx,"tweak32 != NULL");
    if(!enter_runtime(ctx)) return 0;
    return copy_option(ctx,secp_lean_public_tweak(bytes(pub->data,64),bytes(tweak,32),0),out->data,64);
}
int API(xonly_pubkey_tweak_add_check)(const context *ctx,const unsigned char *expected,int parity,
    const xonly_pubkey *pub,const unsigned char *tweak) {
    pubkey result;
    if(!pub) return illegal(ctx,"internal_pubkey != NULL");
    if(!expected) return illegal(ctx,"tweaked_pubkey32 != NULL");
    if(!tweak) return illegal(ctx,"tweak32 != NULL");
    if(!API(xonly_pubkey_tweak_add)(ctx,&result,pub,tweak)) return 0;
    return !compare_bytes(result.data,expected,32) && (int)(result.data[63]&1u)==parity;
}
int API(keypair_create)(const context *ctx,keypair *pair,const unsigned char *secret) {
    pubkey pub; int valid;
    if(!pair) return illegal(ctx,"keypair != NULL");
    memset(pair,0,sizeof(*pair));
    valid=API(ec_pubkey_create)(ctx,&pub,secret);
    if(!secret) return 0;
    for(size_t i=0;i<32;++i) pair->data[i]=secret[i] & (unsigned char)(0u-(unsigned)valid);
    memcpy(pair->data+32,pub.data,64); return valid;
}
int API(keypair_sec)(const context *ctx,unsigned char *out,const keypair *pair) {
    if(!out) return illegal(ctx,"seckey != NULL");
    memset(out,0,32);
    if(!pair) return illegal(ctx,"keypair != NULL");
    memcpy(out,pair->data,32); return 1;
}
int API(keypair_pub)(const context *ctx,pubkey *out,const keypair *pair) {
    if(!out) return illegal(ctx,"pubkey != NULL");
    memset(out,0,sizeof(*out));
    if(!pair) return illegal(ctx,"keypair != NULL");
    if(!keypair_consistent(ctx,pair->data)) return 0; /* FR1 */
    memcpy(out->data,pair->data+32,64); return 1;
}
int API(keypair_xonly_pub)(const context *ctx,xonly_pubkey *out,int *parity,const keypair *pair) {
    pubkey pub;
    if(!out) return illegal(ctx,"pubkey != NULL");
    memset(out,0,sizeof(*out));
    if(!pair) return illegal(ctx,"keypair != NULL");
    if(!keypair_consistent(ctx,pair->data)) return 0; /* FR1 */
    memcpy(pub.data,pair->data+32,64);
    return API(xonly_pubkey_from_pubkey)(ctx,out,parity,&pub);
}
int API(keypair_xonly_tweak_add)(const context *ctx,keypair *pair,const unsigned char *tweak) {
    unsigned char secret[32]; pubkey pub; int valid,public_valid;
    if(!pair) return illegal(ctx,"keypair != NULL");
    if(!tweak) return illegal(ctx,"tweak32 != NULL");
    if(!public_live(ctx,pair->data+32)) return 0;
    if(!API(ec_seckey_verify)(ctx,pair->data)) return illegal(ctx,"ret");
    if(!keypair_consistent(ctx,pair->data)) { memset(pair,0,sizeof(*pair)); return 0; } /* FR1 */
    memcpy(secret,pair->data,32); memcpy(pub.data,pair->data+32,64);
    memset(pair,0,sizeof(*pair));
    valid=secret_transform(ctx,secret,tweak,3,pub.data[63]&1u);
    xonly_pubkey even;
    if(!API(xonly_pubkey_from_pubkey)(ctx,&even,NULL,&pub)) { clear_bytes(secret,32); return 0; }
    public_valid=API(xonly_pubkey_tweak_add)(ctx,&pub,&even,tweak);
    valid &= public_valid;
    for(size_t i=0;i<32;++i) pair->data[i]=secret[i] & (unsigned char)(0u-(unsigned)valid);
    for(size_t i=0;i<64;++i) pair->data[i+32]=pub.data[i] & (unsigned char)(0u-(unsigned)valid);
    clear_bytes(secret,32); return valid;
}
int API(tagged_sha256)(const context *ctx,unsigned char *out,const unsigned char *tag,size_t taglen,
    const unsigned char *message,size_t msglen) {
    if(!out) return illegal(ctx,"hash32 != NULL");
    if(!tag) return illegal(ctx,"tag != NULL");
    if(!message) return illegal(ctx,"msg != NULL");
    if(!enter_runtime(ctx)) return 0;
    return copy_result(ctx,secp_lean_tagged_sha256(bytes(tag,taglen),bytes(message,msglen)),out,32);
}

/* Signature/ECDH adapters: owned Lean objects never escape a native API call.
 * Callback configuration/argument sizes are public. Secret nonce/key arithmetic
 * remains in generated Lean; callback/retry trace contracts remain separate. */
extern lean_object *secp_lean_context_view(lean_object *);
extern lean_object *secp_lean_public_object(lean_object *);
extern lean_object *secp_lean_xonly_object(lean_object *);
extern lean_object *secp_lean_secret_object(lean_object *);
extern uint8_t secp_lean_ecdsa_verify_key(lean_object *, lean_object *, lean_object *);
extern uint8_t secp_lean_recovery_accepts(lean_object *, lean_object *, lean_object *);
extern uint8_t secp_lean_schnorr_verify_keypair(lean_object *, lean_object *, lean_object *);
extern lean_object *secp_lean_ecdsa_parse(lean_object *, uint8_t);
extern lean_object *secp_lean_ecdsa_der(lean_object *);
extern lean_object *secp_lean_ecdsa_normalize(lean_object *);
extern uint8_t secp_lean_ecdsa_verify(lean_object *, lean_object *, lean_object *);
extern lean_object *secp_lean_ecdsa_attempt(lean_object *, lean_object *, lean_object *, lean_object *);
extern lean_object *secp_lean_nonce_rfc6979(lean_object *, lean_object *, lean_object *, lean_object *, uint32_t, uint8_t);
extern lean_object *secp_lean_schnorr_prepare(lean_object *);
extern lean_object *secp_lean_schnorr_start(lean_object *, lean_object *, lean_object *, uint8_t);
extern lean_object *secp_lean_schnorr_point(lean_object *);
extern lean_object *secp_lean_schnorr_finish(lean_object *, lean_object *);
extern uint8_t secp_lean_schnorr_verify(lean_object *, lean_object *, lean_object *);
extern lean_object *secp_lean_nonce_bip340(lean_object *, lean_object *, lean_object *, lean_object *, lean_object *);
extern lean_object *secp_lean_ecdh_point(lean_object *, lean_object *);
extern lean_object *secp_lean_ecdh_hash(lean_object *, lean_object *);

static int signature_parse(const context *ctx, API(ecdsa_signature) *sig, const unsigned char *input, size_t size, uint8_t der) {
    if(!sig) return illegal(ctx,"sig != NULL");
    if(!input) return illegal(ctx,"input != NULL");
    if(!enter_runtime(ctx)) return 0;
    lean_object *result=secp_lean_ecdsa_parse(bytes(input,size),der);
    memset(sig,0,sizeof(*sig));
    return copy_option(ctx,result,sig->data,64);
}
int API(ecdsa_signature_parse_compact)(const context *ctx, API(ecdsa_signature) *sig, const unsigned char *input) {
    return signature_parse(ctx,sig,input,64,0);
}
int API(ecdsa_signature_parse_der)(const context *ctx, API(ecdsa_signature) *sig, const unsigned char *input,size_t size) {
    return signature_parse(ctx,sig,input,size,1);
}
int API(ecdsa_signature_serialize_compact)(const context *ctx,unsigned char *output,const API(ecdsa_signature) *sig) {
    if(!output) return illegal(ctx,"output64 != NULL");
    if(!sig) return illegal(ctx,"sig != NULL");
    memmove(output,sig->data,64); return 1;
}
int API(ecdsa_signature_serialize_der)(const context *ctx,unsigned char *output,size_t *size,const API(ecdsa_signature) *sig) {
    if(!output) return illegal(ctx,"output != NULL");
    if(!size) return illegal(ctx,"outputlen != NULL");
    if(!sig) return illegal(ctx,"sig != NULL");
    if(!enter_runtime(ctx)) return 0;
    lean_object *result=secp_lean_ecdsa_der(bytes(sig->data,64));
    size_t needed=lean_sarray_size(result), available=*size; *size=needed;
    if(needed>72) { lean_dec(result); return internal_error(ctx,"invalid DER result"); }
    if(available<needed) { lean_dec(result); return 0; }
    memcpy(output,lean_sarray_cptr(result),needed); lean_dec(result); return 1;
}
int API(ecdsa_signature_normalize)(const context *ctx,API(ecdsa_signature) *output,const API(ecdsa_signature) *input) {
    unsigned char result[65];
    if(!input) return illegal(ctx,"sigin != NULL");
    if(!enter_runtime(ctx)) return 0;
    if(!copy_result(ctx,secp_lean_ecdsa_normalize(bytes(input->data,64)),result,65)) return 0;
    if(output) memcpy(output->data,result+1,64);
    return result[0];
}
int API(ecdsa_verify)(const context *ctx,const API(ecdsa_signature) *sig,const unsigned char *message,const pubkey *pub) {
    if(!message) return illegal(ctx,"msghash32 != NULL");
    if(!sig) return illegal(ctx,"sig != NULL");
    if(!pub) return illegal(ctx,"pubkey != NULL");
    if(!enter_runtime(ctx)) return 0;
    if(API(ecdsa_signature_normalize)(ctx,NULL,sig)) return 0;
    if(!public_live(ctx,pub->data)) return 0;
    return secp_lean_ecdsa_verify(secp_lean_public_object(bytes(pub->data,64)),bytes(message,32),bytes(sig->data,64));
}
static int nonce_rfc6979(unsigned char *output,const unsigned char *message,const unsigned char *secret,
    const unsigned char *algorithm,void *data,unsigned int counter) {
    if(!output || !message || !secret) return illegal(NULL,"nonce arguments != NULL");
    if(!enter_runtime(NULL)) return 0;
    return copy_result(NULL,secp_lean_nonce_rfc6979(bytes(message,32),bytes(secret,32),bytes(data,data?32:0),
        bytes(algorithm,algorithm?16:0),counter,(uint8_t)((data?1:0)|(algorithm?2:0))),output,32);
}
const API(nonce_function) API(nonce_function_rfc6979)=nonce_rfc6979;
const API(nonce_function) API(nonce_function_default)=nonce_rfc6979;
static int ecdsa_sign_inner(const context *ctx,unsigned char output[65],const unsigned char *message,const unsigned char *secret,
    API(nonce_function) noncefp,const void *ndata) {
    unsigned char nonce[32]={0},result[66]={0},message_copy[32]; unsigned int counter=0;
    lean_object *view,*key; int valid,ret=0;
    if(!noncefp) noncefp=API(nonce_function_default);
    valid=secp_lean_secret_verify(bytes(secret,32));
    key=secp_lean_secret_object(bytes(secret,32));
    memcpy(message_copy,message,32);
    view=secp_lean_context_view(bytes(ctx->payload,200));
    for(;;++counter) {
        if(!noncefp(nonce,message,secret,NULL,(void *)ndata,counter)) break;
        lean_inc(view); lean_inc(key);
        if(!copy_result(ctx,secp_lean_ecdsa_attempt(view,key,bytes(message_copy,32),bytes(nonce,32)),result,66)) break;
        ret=result[0]; if(ret) break;
    }
    ret &= valid;
    for(size_t i=0;i<65;++i) output[i]=result[i+1] & (unsigned char)(0u-(unsigned)ret);
    lean_dec(view); lean_dec(key);
    clear_bytes(nonce,sizeof(nonce)); clear_bytes(result,sizeof(result)); clear_bytes(message_copy,sizeof(message_copy));
    return ret;
}
int API(ecdsa_sign)(const context *ctx,API(ecdsa_signature) *sig,const unsigned char *message,const unsigned char *secret,
    API(nonce_function) noncefp,const void *ndata) {
    unsigned char output[65];int ret;
    if(!ctx || !ctx->built) return illegal(ctx,"secp256k1_context_is_proper(ctx)");
    if(!message) return illegal(ctx,"msghash32 != NULL");
    if(!sig) return illegal(ctx,"signature != NULL");
    if(!secret) return illegal(ctx,"seckey != NULL");
    if(!enter_runtime(ctx)) return 0;
    ret=ecdsa_sign_inner(ctx,output,message,secret,noncefp,ndata);
    if(ret) TEST_CORRUPT(output);
    /* FR0: release only a signature that verifies against d*G (Lean ECDSA.checkedSig); otherwise zero, return 0. */
    if(ret && !secp_lean_ecdsa_verify_key(secp_lean_secret_object(bytes(secret,32)),bytes(message,32),bytes(output,64))) ret=0;
    if(!ret) clear_bytes(output,sizeof(output));
    memcpy(sig->data,output,64);clear_bytes(output,sizeof(output));return ret;
}
static int nonce_bip340(unsigned char *output,const unsigned char *message,size_t msglen,const unsigned char *secret,
    const unsigned char *public_key,const unsigned char *algorithm,size_t algolen,void *data) {
    unsigned char zero[32]={0};
    if(!algorithm) return 0;
    if(!output || (!message && msglen) || !secret || !public_key) return illegal(NULL,"nonce arguments != NULL");
    if(!enter_runtime(NULL)) return 0;
    return copy_result(NULL,secp_lean_nonce_bip340(bytes(message,msglen),bytes(secret,32),bytes(public_key,32),
        bytes(algorithm,algolen),bytes(data?data:zero,32)),output,32);
}
const API(nonce_function_hardened) API(nonce_function_bip340)=nonce_bip340;
static int schnorr_sign(const context *ctx,unsigned char *signature,const unsigned char *message,size_t size,
    const keypair *pair,API(nonce_function_hardened) noncefp,void *ndata) {
    static const unsigned char algorithm[]="BIP0340/nonce";
    unsigned char prepared[64],nonce[32]={0}; lean_object *object,*result,*hashed;
    int valid,ret;
    if(!ctx || !ctx->built) return illegal(ctx,"secp256k1_context_is_proper(ctx)");
    if(!signature) return illegal(ctx,"sig64 != NULL");
    if(!message && size) return illegal(ctx,"msg != NULL || msglen == 0");
    if(!pair) return illegal(ctx,"keypair != NULL");
    if(!public_live(ctx,pair->data+32) || !enter_runtime(ctx)) return 0;
    if(!secp_lean_secret_verify(bytes(pair->data,32))) return illegal(ctx,"ret");
    if(!noncefp) noncefp=API(nonce_function_bip340);
    object=keypair_object_checked(pair->data); /* FR1: fail closed on stored pk != d*G */
    if(!object) { memset(signature,0,64); return 0; }
    lean_inc(object); lean_inc(object);
    if(!copy_result(ctx,secp_lean_schnorr_prepare(object),prepared,64)) { lean_dec(object); lean_dec(object); return 0; }
    valid=!!noncefp(nonce,message,size,prepared,prepared+32,algorithm,sizeof(algorithm)-1,ndata);
    result=secp_lean_schnorr_start(secp_lean_context_view(bytes(ctx->payload,200)),object,bytes(nonce,32),(uint8_t)valid);
    /* C publishes R.x before challenge hashing reads msg. The input and output
     * ranges may overlap; snapshotting msg before this store changes s. */
    lean_inc(result);
    if(!copy_result(ctx,secp_lean_schnorr_point(result),signature,32)) {
        lean_dec(result); lean_dec(object); clear_bytes(prepared,sizeof(prepared)); clear_bytes(nonce,sizeof(nonce)); return 0;
    }
    hashed=bytes(message,size); lean_inc(hashed);
    result=secp_lean_schnorr_finish(result,hashed);
    memset(signature,0,64); ret=copy_option(ctx,result,signature,64);
    if(ret) TEST_CORRUPT(signature);
    /* FR0: release only a signature that verifies against the keypair's STORED public key over the exact message bytes
     * the challenge hashed (Lean Schnorr.checkedSig); otherwise zero the output and return 0. */
    if(ret) { if(!secp_lean_schnorr_verify_keypair(object,hashed,bytes(signature,64))) ret=0; } /* consumes object, hashed */
    else { lean_dec(object); lean_dec(hashed); }
    if(!ret) memset(signature,0,64);
    clear_bytes(prepared,sizeof(prepared)); clear_bytes(nonce,sizeof(nonce)); return ret;
}
int API(schnorrsig_sign32)(const context *ctx,unsigned char *signature,const unsigned char *message,const keypair *pair,const unsigned char *aux) {
    return schnorr_sign(ctx,signature,message,32,pair,API(nonce_function_bip340),(void *)aux);
}
int API(schnorrsig_sign)(const context *ctx,unsigned char *signature,const unsigned char *message,const keypair *pair,const unsigned char *aux) {
    return API(schnorrsig_sign32)(ctx,signature,message,pair,aux);
}
int API(schnorrsig_sign_custom)(const context *ctx,unsigned char *signature,const unsigned char *message,size_t size,
    const keypair *pair,API(schnorrsig_extraparams) *extra) {
    static const unsigned char magic[4]=SECP256K1_SCHNORRSIG_EXTRAPARAMS_MAGIC;
    if(extra && memcmp(extra->magic,magic,4)) return illegal(ctx,"extraparams magic");
    return schnorr_sign(ctx,signature,message,size,pair,extra?extra->noncefp:NULL,extra?extra->ndata:NULL);
}
int API(schnorrsig_verify)(const context *ctx,const unsigned char *signature,const unsigned char *message,size_t size,const xonly_pubkey *pub) {
    if(!signature) return illegal(ctx,"sig64 != NULL");
    if(!message && size) return illegal(ctx,"msg != NULL || msglen == 0");
    if(!public_live(ctx,pub?pub->data:NULL) || !enter_runtime(ctx)) return 0;
    return secp_lean_schnorr_verify(secp_lean_xonly_object(bytes(pub->data,64)),bytes(message,size),bytes(signature,64));
}
static int ecdh_hash(unsigned char *output,const unsigned char *x,const unsigned char *y,void *data) {
    (void)data;
    if(!output || !x || !y) return illegal(NULL,"hash arguments != NULL");
    if(!enter_runtime(NULL)) return 0;
    return copy_result(NULL,secp_lean_ecdh_hash(bytes(x,32),bytes(y,32)),output,32);
}
const API(ecdh_hash_function) API(ecdh_hash_function_sha256)=ecdh_hash;
const API(ecdh_hash_function) API(ecdh_hash_function_default)=ecdh_hash;
int API(ecdh)(const context *ctx,unsigned char *output,const pubkey *pub,const unsigned char *secret,
    API(ecdh_hash_function) hashfp,void *data) {
    unsigned char result[65]; int ret;
    if(!output) return illegal(ctx,"output != NULL");
    if(!pub) return illegal(ctx,"point != NULL");
    if(!secret) return illegal(ctx,"scalar != NULL");
    if(!public_live(ctx,pub->data) || !enter_runtime(ctx)) return 0;
    if(!copy_result(ctx,secp_lean_ecdh_point(bytes(pub->data,64),bytes(secret,32)),result,65)) return 0;
    if(!hashfp) hashfp=API(ecdh_hash_function_default);
    ret=!!hashfp(output,result+1,result+33,data) & result[0];
    clear_bytes(result,sizeof(result)); return ret;
}

extern lean_object *secp_lean_recovery_recover(lean_object *,lean_object *);
int API(ecdsa_recoverable_signature_parse_compact)(const context *ctx,API(ecdsa_recoverable_signature) *sig,
    const unsigned char *input,int id) {
    API(ecdsa_signature) ordinary;int ret;
    if(!sig) return illegal(ctx,"sig != NULL");
    if(!input) return illegal(ctx,"input64 != NULL");
    if(id<0 || id>3) return illegal(ctx,"recid >= 0 && recid <= 3");
    ret=API(ecdsa_signature_parse_compact)(ctx,&ordinary,input);
    memset(sig,0,sizeof(*sig));
    if(ret) {memcpy(sig->data,ordinary.data,64);sig->data[64]=(unsigned char)id;}
    return ret;
}
int API(ecdsa_recoverable_signature_serialize_compact)(const context *ctx,unsigned char *output,int *id,
    const API(ecdsa_recoverable_signature) *sig) {
    unsigned char compact[64];unsigned char recovery_id;
    if(!output) return illegal(ctx,"output64 != NULL");
    if(!sig) return illegal(ctx,"sig != NULL");
    if(!id) return illegal(ctx,"recid != NULL");
    memcpy(compact,sig->data,64);recovery_id=sig->data[64];
    *id=recovery_id;memcpy(output,compact,64);return 1;
}
int API(ecdsa_recoverable_signature_convert)(const context *ctx,API(ecdsa_signature) *output,
    const API(ecdsa_recoverable_signature) *input) {
    if(!output) return illegal(ctx,"sig != NULL");
    if(!input) return illegal(ctx,"sigin != NULL");
    memmove(output->data,input->data,64);return 1;
}
int API(ecdsa_sign_recoverable)(const context *ctx,API(ecdsa_recoverable_signature) *sig,
    const unsigned char *message,const unsigned char *secret,API(nonce_function) noncefp,const void *ndata) {
    unsigned char output[65];int ret;
    if(!ctx || !ctx->built) return illegal(ctx,"secp256k1_context_is_proper(ctx)");
    if(!message) return illegal(ctx,"msghash32 != NULL");
    if(!sig) return illegal(ctx,"signature != NULL");
    if(!secret) return illegal(ctx,"seckey != NULL");
    if(!enter_runtime(ctx)) return 0;
    ret=ecdsa_sign_inner(ctx,output,message,secret,noncefp,ndata);
    if(ret) TEST_CORRUPT(output);
    /* FR0: release only if ECDSA verify vs d*G accepts AND recovery returns d*G (Lean Recovery.checkedSig). */
    if(ret && !secp_lean_recovery_accepts(secp_lean_secret_object(bytes(secret,32)),bytes(message,32),bytes(output,65))) ret=0;
    if(!ret) clear_bytes(output,sizeof(output));
    memcpy(sig->data,output,65);clear_bytes(output,sizeof(output));return ret;
}
int API(ecdsa_recover)(const context *ctx,pubkey *output,const API(ecdsa_recoverable_signature) *sig,const unsigned char *message) {
    lean_object *result;
    if(!message) return illegal(ctx,"msghash32 != NULL");
    if(!sig) return illegal(ctx,"signature != NULL");
    if(!output) return illegal(ctx,"pubkey != NULL");
    if(!enter_runtime(ctx)) return 0;
    result=secp_lean_recovery_recover(bytes(sig->data,65),bytes(message,32));
    memset(output,0,sizeof(*output));return copy_option(ctx,result,output->data,64);
}

extern lean_object *secp_lean_ellswift_encode(lean_object *,lean_object *);
extern lean_object *secp_lean_ellswift_decode(lean_object *);
extern lean_object *secp_lean_ellswift_create(lean_object *,lean_object *,lean_object *,uint8_t);
extern lean_object *secp_lean_ellswift_point(lean_object *,lean_object *,lean_object *,uint8_t);
extern lean_object *secp_lean_ellswift_hash(lean_object *,lean_object *,lean_object *,lean_object *,uint8_t);

int API(ellswift_encode)(const context *ctx,unsigned char *output,const pubkey *pub,const unsigned char *randomness) {
    if(!output) return illegal(ctx,"ell64 != NULL");
    if(!pub) return illegal(ctx,"pubkey != NULL");
    if(!randomness) return illegal(ctx,"rnd32 != NULL");
    if(!public_live(ctx,pub->data)) {memset(output,0,64);return 0;}
    if(!enter_runtime(ctx)) return 0;
    return copy_option(ctx,secp_lean_ellswift_encode(secp_lean_public_object(bytes(pub->data,64)),
        bytes(randomness,32)),output,64);
}
int API(ellswift_decode)(const context *ctx,pubkey *pub,const unsigned char *encoding) {
    if(!pub) return illegal(ctx,"pubkey != NULL");
    if(!encoding) return illegal(ctx,"ell64 != NULL");
    if(!enter_runtime(ctx)) return 0;
    return copy_option(ctx,secp_lean_ellswift_decode(bytes(encoding,64)),pub->data,64);
}
int API(ellswift_create)(const context *ctx,unsigned char *output,const unsigned char *secret,const unsigned char *auxiliary) {
    unsigned char result[65];int ret;
    if(!output) return illegal(ctx,"ell64 != NULL");
    /* Upstream clears output before reading either input, including aliases. */
    memset(output,0,64);
    if(!ctx || !ctx->built) return illegal(ctx,"secp256k1_context_is_proper(ctx)");
    if(!secret) return illegal(ctx,"seckey32 != NULL");
    if(!enter_runtime(ctx)) return 0;
    if(!copy_option(ctx,secp_lean_ellswift_create(secp_lean_context_view(bytes(ctx->payload,200)),
        bytes(secret,32),bytes(auxiliary,auxiliary?32:0),(uint8_t)!!auxiliary),result,65)) return 0;
    ret=result[0];memcpy(output,result+1,64);clear_bytes(result,sizeof(result));return ret;
}
static int ellswift_hash(unsigned char *output,const unsigned char *x,const unsigned char *a,const unsigned char *b,
    void *data,uint8_t bip324) {
    if(!output || !x || !a || !b || (!bip324 && !data)) return illegal(NULL,"hash arguments != NULL");
    if(!enter_runtime(NULL)) return 0;
    return copy_result(NULL,secp_lean_ellswift_hash(bytes(x,32),bytes(a,64),bytes(b,64),
        bytes(data,bip324?0:64),bip324),output,32);
}
static int ellswift_hash_prefix(unsigned char *output,const unsigned char *x,const unsigned char *a,
    const unsigned char *b,void *data) { return ellswift_hash(output,x,a,b,data,0); }
static int ellswift_hash_bip324(unsigned char *output,const unsigned char *x,const unsigned char *a,
    const unsigned char *b,void *data) { return ellswift_hash(output,x,a,b,data,1); }
const API(ellswift_xdh_hash_function) API(ellswift_xdh_hash_function_prefix)=ellswift_hash_prefix;
const API(ellswift_xdh_hash_function) API(ellswift_xdh_hash_function_bip324)=ellswift_hash_bip324;
int API(ellswift_xdh)(const context *ctx,unsigned char *output,const unsigned char *a,const unsigned char *b,
    const unsigned char *secret,int party,API(ellswift_xdh_hash_function) hashfp,void *data) {
    unsigned char result[33];int ret;
    if(!output) return illegal(ctx,"output != NULL");
    if(!a) return illegal(ctx,"ell_a64 != NULL");
    if(!b) return illegal(ctx,"ell_b64 != NULL");
    if(!secret) return illegal(ctx,"seckey32 != NULL");
    if(!hashfp) return illegal(ctx,"hashfp != NULL");
    if(!enter_runtime(ctx)) return 0;
    if(!copy_option(ctx,secp_lean_ellswift_point(bytes(a,64),bytes(b,64),bytes(secret,32),(uint8_t)!!party),result,33)) return 0;
    ret=!!hashfp(output,result+1,a,b,data) & result[0];
    clear_bytes(result,sizeof(result));return ret;
}

#include "musig.h"
