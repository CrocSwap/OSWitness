/* Included by context.c: native storage, validation and consumption only.
 * All cryptographic computation remains in generated Lean. These tags/layouts
 * belong to this implementation, not upstream's opaque representation. */
static const unsigned char musig_cache_magic[4]={'L','M','K','C'};
static const unsigned char musig_secret_magic[4]={'L','M','S','N'};
static const unsigned char musig_nonce_magic[4]={'L','M','P','N'};
static const unsigned char musig_aggregate_magic[4]={'L','M','A','N'};
static const unsigned char musig_session_magic[4]={'L','M','S','S'};
static const unsigned char musig_partial_magic[4]={'L','M','P','S'};
extern lean_object *secp_lean_musig_cache_object(lean_object *,lean_object *,lean_object *,uint8_t);
extern lean_object *secp_lean_musig_cache_present(lean_object *);
extern lean_object *secp_lean_musig_nonce_object(lean_object *,lean_object *);
extern lean_object *secp_lean_musig_aggregate_object(lean_object *);
extern lean_object *secp_lean_musig_secret_object(lean_object *,lean_object *);
extern lean_object *secp_lean_musig_session_object(lean_object *);
extern lean_object *secp_lean_musig_parse(lean_object *,uint8_t);
extern lean_object *secp_lean_musig_keyagg(lean_object *);
extern lean_object *secp_lean_musig_tweak(lean_object *,lean_object *,uint8_t);
extern lean_object *secp_lean_musig_noncegen(lean_object *,lean_object *,lean_object *,lean_object *,uint8_t);
extern lean_object *secp_lean_musig_nonceagg(lean_object *);
extern lean_object *secp_lean_musig_process(lean_object *,lean_object *,lean_object *);
extern lean_object *secp_lean_musig_sign(lean_object *,lean_object *,lean_object *,lean_object *);
extern uint8_t secp_lean_musig_verify(lean_object *,lean_object *,lean_object *,lean_object *,lean_object *);
extern lean_object *secp_lean_musig_aggregate(lean_object *,lean_object *);

static unsigned char musig_nonzero(const unsigned char *data,size_t size) {
    unsigned char result=0;for(size_t i=0;i<size;++i) result|=data[i];return result;
}
static int musig_live(const context *ctx,const unsigned char *data,const unsigned char magic[4]) {
    return !memcmp(data,magic,4) ? 1 : illegal(ctx,"initialized MuSig object");
}
static void musig_save(unsigned char *data,const unsigned char magic[4],const unsigned char *payload,size_t size) {
    memcpy(data,magic,4);memcpy(data+4,payload,size);
}
static lean_object *musig_cache_object(const unsigned char *data) {
    int second=!!musig_nonzero(data+68,32);
    return secp_lean_musig_cache_object(bytes(data+4,193),secp_lean_public_object(bytes(data+4,64)),
        secp_lean_public_object(bytes(data+(second?68:4),64)),(uint8_t)second);
}
static lean_object *musig_nonce_object(const unsigned char *data) {
    return secp_lean_musig_nonce_object(secp_lean_public_object(bytes(data+4,64)),secp_lean_public_object(bytes(data+68,64)));
}
static int musig_parse(const context *ctx,unsigned char *out,const unsigned char *input,uint8_t kind) {
    unsigned char result[128];size_t size=kind==2?32:128;
    const unsigned char *magic=kind==0?musig_nonce_magic:kind==1?musig_aggregate_magic:musig_partial_magic;
    if(!out) return illegal(ctx,"nonce/signature != NULL");
    if(!input) return illegal(ctx,"input != NULL");
    /* Partial parse invalidates output before reading input; nonce parse does
     * not change its output on failure. */
    if(kind==2) memset(out,0,36);
    if(!enter_runtime(ctx)) return 0;
    if(!copy_option(ctx,secp_lean_musig_parse(bytes(input,kind==2?32:66),kind),result,size)) return 0;
    musig_save(out,magic,result,size);return 1;
}
int API(musig_pubnonce_parse)(const context *ctx,API(musig_pubnonce) *nonce,const unsigned char *input) {
    return musig_parse(ctx,nonce?nonce->data:NULL,input,0);
}
int API(musig_aggnonce_parse)(const context *ctx,API(musig_aggnonce) *nonce,const unsigned char *input) {
    return musig_parse(ctx,nonce?nonce->data:NULL,input,1);
}
int API(musig_partial_sig_parse)(const context *ctx,API(musig_partial_sig) *sig,const unsigned char *input) {
    return musig_parse(ctx,sig?sig->data:NULL,input,2);
}
static int musig_serialize_nonce(const context *ctx,unsigned char *output,const unsigned char *data,int aggregate) {
    if(!output) return illegal(ctx,"out66 != NULL");
    memset(output,0,66);
    if(!data) return illegal(ctx,"nonce != NULL");
    if(!musig_live(ctx,data,aggregate?musig_aggregate_magic:musig_nonce_magic)) return 0;
    for(size_t i=0;i<2;++i) {
        const unsigned char *point=data+4+64*i;
        if(!aggregate || musig_nonzero(point,64)) {
            output[33*i]=(unsigned char)(2u | (point[63]&1u));memcpy(output+33*i+1,point,32);
        }
    }
    return 1;
}
int API(musig_pubnonce_serialize)(const context *ctx,unsigned char *output,const API(musig_pubnonce) *nonce) {
    return musig_serialize_nonce(ctx,output,nonce?nonce->data:NULL,0);
}
int API(musig_aggnonce_serialize)(const context *ctx,unsigned char *output,const API(musig_aggnonce) *nonce) {
    return musig_serialize_nonce(ctx,output,nonce?nonce->data:NULL,1);
}
int API(musig_partial_sig_serialize)(const context *ctx,unsigned char *output,const API(musig_partial_sig) *sig) {
    if(!output) return illegal(ctx,"out32 != NULL");
    if(!sig) return illegal(ctx,"sig != NULL");
    if(!musig_live(ctx,sig->data,musig_partial_magic)) return 0;
    memmove(output,sig->data+4,32);return 1;
}
int API(musig_pubkey_agg)(const context *ctx,xonly_pubkey *out,API(musig_keyagg_cache) *cache,
    const pubkey * const *keys,size_t count) {
    lean_object *inputs;unsigned char result[193];pubkey full;
    if(out) memset(out,0,sizeof(*out));
    if(!keys) return illegal(ctx,"pubkeys != NULL");
    if(!count) return illegal(ctx,"n_pubkeys > 0");
    if(count>SIZE_MAX/sizeof(void *)) return illegal(ctx,"key array size overflow");
    for(size_t i=0;i<count;++i) if(!keys[i]) return illegal(ctx,"pubkeys[i] != NULL");
    if(!enter_runtime(ctx)) return 0;
    inputs=lean_alloc_array(0,count);
    for(size_t i=0;i<count;++i) {
        if(!public_live(ctx,keys[i]->data)) {lean_dec(inputs);return 0;}
        inputs=lean_array_push(inputs,secp_lean_public_object(bytes(keys[i]->data,64)));
    }
    if(!copy_option(ctx,secp_lean_musig_keyagg(inputs),result,193)) return 0;
    if(cache) musig_save(cache->data,musig_cache_magic,result,193);
    if(out) {memcpy(full.data,result,64);return API(xonly_pubkey_from_pubkey)(ctx,out,NULL,&full);}
    return 1;
}
int API(musig_pubkey_get)(const context *ctx,pubkey *out,const API(musig_keyagg_cache) *cache) {
    if(!out) return illegal(ctx,"agg_pk != NULL");
    memset(out,0,sizeof(*out));
    if(!cache) return illegal(ctx,"keyagg_cache != NULL");
    if(!musig_live(ctx,cache->data,musig_cache_magic)) return 0;
    memcpy(out->data,cache->data+4,64);return 1;
}
static int musig_tweak(const context *ctx,pubkey *out,API(musig_keyagg_cache) *cache,const unsigned char *tweak,uint8_t xonly) {
    unsigned char result[193];
    if(out) memset(out,0,sizeof(*out));
    if(!cache) return illegal(ctx,"keyagg_cache != NULL");
    if(!tweak) return illegal(ctx,"tweak32 != NULL");
    if(!musig_live(ctx,cache->data,musig_cache_magic) || !enter_runtime(ctx)) return 0;
    if(!copy_option(ctx,secp_lean_musig_tweak(musig_cache_object(cache->data),bytes(tweak,32),xonly),result,193)) return 0;
    musig_save(cache->data,musig_cache_magic,result,193);if(out) memcpy(out->data,result,64);return 1;
}
int API(musig_pubkey_ec_tweak_add)(const context *ctx,pubkey *out,API(musig_keyagg_cache) *cache,const unsigned char *tweak) {
    return musig_tweak(ctx,out,cache,tweak,0);
}
int API(musig_pubkey_xonly_tweak_add)(const context *ctx,pubkey *out,API(musig_keyagg_cache) *cache,const unsigned char *tweak) {
    return musig_tweak(ctx,out,cache,tweak,1);
}
static int musig_nonce_internal(const context *ctx,API(musig_secnonce) *secret_out,API(musig_pubnonce) *public_out,
    const unsigned char *randomness,const unsigned char *secret,const pubkey *pub,const unsigned char *message,
    const API(musig_keyagg_cache) *cache,const unsigned char *extra) {
    unsigned char result[257];lean_object *inputs,*aggregate=lean_box(0);int ret;
    if(!public_out) return illegal(ctx,"pubnonce != NULL");
    memset(public_out,0,sizeof(*public_out));
    if(!pub) return illegal(ctx,"pubkey != NULL");
    if(!ctx || !ctx->built) return illegal(ctx,"secp256k1_context_is_proper(ctx)");
    if(cache && !musig_live(ctx,cache->data,musig_cache_magic)) return 0;
    if(!public_live(ctx,pub->data) || !enter_runtime(ctx)) return 0;
    if(cache) aggregate=secp_lean_musig_cache_present(musig_cache_object(cache->data));
    inputs=lean_alloc_array(0,5);
    inputs=lean_array_push(inputs,bytes(randomness,32));inputs=lean_array_push(inputs,bytes(secret,secret?32:0));
    inputs=lean_array_push(inputs,bytes(message,message?32:0));inputs=lean_array_push(inputs,bytes(NULL,0));
    inputs=lean_array_push(inputs,bytes(extra,extra?32:0));
    if(!copy_option(ctx,secp_lean_musig_noncegen(secp_lean_context_view(bytes(ctx->payload,200)),
        secp_lean_public_object(bytes(pub->data,64)),inputs,aggregate,(uint8_t)((secret?1:0)|(message?2:0)|(extra?8:0))),result,257)) return 0;
    ret=result[0];
    for(size_t i=0;i<132;++i) secret_out->data[i]=(i<4?musig_secret_magic[i]:result[i-3]) & (unsigned char)(0u-(unsigned)ret);
    musig_save(public_out->data,musig_nonce_magic,result+129,128);clear_bytes(result,sizeof(result));return ret;
}
int API(musig_nonce_gen)(const context *ctx,API(musig_secnonce) *secret_out,API(musig_pubnonce) *public_out,
    unsigned char *randomness,const unsigned char *secret,const pubkey *pub,const unsigned char *message,
    const API(musig_keyagg_cache) *cache,const unsigned char *extra) {
    int ret;
    if(!secret_out) return illegal(ctx,"secnonce != NULL");
    clear_bytes(secret_out,sizeof(*secret_out));
    if(!randomness) return illegal(ctx,"session_secrand32 != NULL");
    if(!musig_nonzero(randomness,32)) return 0;
    ret=musig_nonce_internal(ctx,secret_out,public_out,randomness,secret,pub,message,cache,extra);
    for(size_t i=0;i<32;++i) randomness[i] &= (unsigned char)(0u-(unsigned)!ret);
    return ret;
}
int API(musig_nonce_gen_counter)(const context *ctx,API(musig_secnonce) *secret_out,API(musig_pubnonce) *public_out,
    uint64_t counter,const keypair *pair,const unsigned char *message,const API(musig_keyagg_cache) *cache,const unsigned char *extra) {
    unsigned char randomness[32]={0},secret[32];pubkey pub;int ret;
    if(!secret_out) return illegal(ctx,"secnonce != NULL");
    clear_bytes(secret_out,sizeof(*secret_out));
    if(!pair) return illegal(ctx,"keypair != NULL");
    for(size_t i=0;i<8;++i) randomness[i]=(unsigned char)(counter>>(56-8*i));
    memcpy(secret,pair->data,32);memcpy(pub.data,pair->data+32,64);
    ret=musig_nonce_internal(ctx,secret_out,public_out,randomness,secret,&pub,message,cache,extra);
    clear_bytes(secret,sizeof(secret));return ret;
}
int API(musig_nonce_agg)(const context *ctx,API(musig_aggnonce) *out,const API(musig_pubnonce) * const *nonces,size_t count) {
    lean_object *inputs;unsigned char result[128];
    if(!out) return illegal(ctx,"aggnonce != NULL");
    if(!nonces) return illegal(ctx,"pubnonces != NULL");
    if(!count) return illegal(ctx,"n_pubnonces > 0");
    if(count>SIZE_MAX/sizeof(void *)) return illegal(ctx,"nonce array size overflow");
    for(size_t i=0;i<count;++i) if(!nonces[i]) return illegal(ctx,"pubnonces[i] != NULL");
    for(size_t i=0;i<count;++i) if(!musig_live(ctx,nonces[i]->data,musig_nonce_magic)) return 0;
    if(!enter_runtime(ctx)) return 0;
    inputs=lean_alloc_array(0,count);for(size_t i=0;i<count;++i) inputs=lean_array_push(inputs,musig_nonce_object(nonces[i]->data));
    if(!copy_option(ctx,secp_lean_musig_nonceagg(inputs),result,128)) return 0;
    musig_save(out->data,musig_aggregate_magic,result,128);return 1;
}
int API(musig_nonce_process)(const context *ctx,API(musig_session) *out,const API(musig_aggnonce) *nonce,
    const unsigned char *message,const API(musig_keyagg_cache) *cache) {
    unsigned char result[129];
    if(!out) return illegal(ctx,"session != NULL");
    if(!nonce) return illegal(ctx,"aggnonce != NULL");
    if(!message) return illegal(ctx,"msg32 != NULL");
    if(!cache) return illegal(ctx,"keyagg_cache != NULL");
    if(!musig_live(ctx,cache->data,musig_cache_magic) || !musig_live(ctx,nonce->data,musig_aggregate_magic) || !enter_runtime(ctx)) return 0;
    if(!copy_option(ctx,secp_lean_musig_process(secp_lean_musig_aggregate_object(bytes(nonce->data+4,128)),
        bytes(message,32),musig_cache_object(cache->data)),result,129)) return 0;
    musig_save(out->data,musig_session_magic,result,129);return 1;
}
int API(musig_partial_sign)(const context *ctx,API(musig_partial_sig) *out,API(musig_secnonce) *nonce,
    const keypair *pair,const API(musig_keyagg_cache) *cache,const API(musig_session) *session) {
    unsigned char payload[132],result[32];int loaded,ret=0;lean_object *checked;
    if(!nonce) return illegal(ctx,"secnonce != NULL");
    memcpy(payload,nonce->data,132);loaded=musig_live(ctx,payload,musig_secret_magic);
    if(loaded && !musig_nonzero(payload+4,64)) loaded=illegal(ctx,"nonzero secret nonce");
    clear_bytes(nonce,sizeof(*nonce));
    if(!loaded) goto cleanup;
    if(!out) {illegal(ctx,"partial_sig != NULL");goto cleanup;}
    if(!pair) {illegal(ctx,"keypair != NULL");goto cleanup;}
    if(!cache) {illegal(ctx,"keyagg_cache != NULL");goto cleanup;}
    if(!session) {illegal(ctx,"session != NULL");goto cleanup;}
    if(!public_live(ctx,pair->data+32) || !enter_runtime(ctx)) goto cleanup;
    if(!secp_lean_secret_verify(bytes(pair->data,32))) {illegal(ctx,"ret");goto cleanup;}
    if(memcmp(payload+68,pair->data+32,64)) {illegal(ctx,"nonce public key matches keypair");goto cleanup;}
    if(!musig_live(ctx,cache->data,musig_cache_magic) || !musig_live(ctx,session->data,musig_session_magic)) goto cleanup;
    checked=keypair_object_checked(pair->data); /* FR1: fail closed on stored pk != d*G */
    if(!checked) goto cleanup;
    /* FR0: secp_lean_musig_sign (Lean MuSig.partialSignData) releases a partial signature only if partialVerify
     * accepts it against the signer's own public nonce and stored public key; none otherwise. */
    ret=copy_option(ctx,secp_lean_musig_sign(secp_lean_musig_secret_object(bytes(payload+4,128),
        secp_lean_public_object(bytes(payload+68,64))),checked,
        musig_cache_object(cache->data),secp_lean_musig_session_object(bytes(session->data+4,129))),result,32);
    if(ret) musig_save(out->data,musig_partial_magic,result,32);
cleanup:
    if(!ret && out) clear_bytes(out,sizeof(*out)); /* FR0: zero output on reject */
    clear_bytes(payload,sizeof(payload));clear_bytes(result,sizeof(result));return ret;
}
int API(musig_partial_sig_verify)(const context *ctx,const API(musig_partial_sig) *sig,const API(musig_pubnonce) *nonce,
    const pubkey *pub,const API(musig_keyagg_cache) *cache,const API(musig_session) *session) {
    if(!sig) return illegal(ctx,"partial_sig != NULL");
    if(!nonce) return illegal(ctx,"pubnonce != NULL");
    if(!pub) return illegal(ctx,"pubkey != NULL");
    if(!cache) return illegal(ctx,"keyagg_cache != NULL");
    if(!session) return illegal(ctx,"session != NULL");
    if(!musig_live(ctx,session->data,musig_session_magic) || !musig_live(ctx,nonce->data,musig_nonce_magic) ||
       !public_live(ctx,pub->data) || !musig_live(ctx,cache->data,musig_cache_magic) ||
       !musig_live(ctx,sig->data,musig_partial_magic) || !enter_runtime(ctx)) return 0;
    return secp_lean_musig_verify(bytes(sig->data+4,32),musig_nonce_object(nonce->data),
        secp_lean_public_object(bytes(pub->data,64)),musig_cache_object(cache->data),
        secp_lean_musig_session_object(bytes(session->data+4,129)));
}
int API(musig_partial_sig_agg)(const context *ctx,unsigned char *out,const API(musig_session) *session,
    const API(musig_partial_sig) * const *signatures,size_t count) {
    lean_object *inputs;
    if(!out) return illegal(ctx,"sig64 != NULL");
    if(!session) return illegal(ctx,"session != NULL");
    if(!signatures) return illegal(ctx,"partial_sigs != NULL");
    if(!count) return illegal(ctx,"n_sigs > 0");
    if(count>SIZE_MAX/sizeof(void *)) return illegal(ctx,"signature array size overflow");
    for(size_t i=0;i<count;++i) if(!signatures[i]) return illegal(ctx,"partial_sigs[i] != NULL");
    if(!musig_live(ctx,session->data,musig_session_magic)) return 0;
    for(size_t i=0;i<count;++i) if(!musig_live(ctx,signatures[i]->data,musig_partial_magic)) return 0;
    if(!enter_runtime(ctx)) return 0;
    inputs=lean_alloc_array(0,count);for(size_t i=0;i<count;++i) inputs=lean_array_push(inputs,bytes(signatures[i]->data+4,32));
    return copy_option(ctx,secp_lean_musig_aggregate(inputs,secp_lean_musig_session_object(bytes(session->data+4,129))),out,64);
}
