#include "secp256k1_lean.h"
#include <stdio.h>
int main(void) {
  unsigned char msg[32], sk[32]; for (int i = 0; i < 32; i++) { msg[i] = (unsigned char)i; sk[i] = (unsigned char)(i + 1); }
  secp256k1_context *ctx = secp256k1_context_create(1);
  secp256k1_ecdsa_signature sig;
  int ok = secp256k1_ecdsa_sign(ctx, &sig, msg, sk, NULL, NULL);
  printf("ok=%d first=%02x\n", ok, sig.data[0]);
  secp256k1_context_destroy(ctx);
  return 0;
}
