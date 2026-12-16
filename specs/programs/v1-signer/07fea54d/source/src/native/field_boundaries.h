#ifndef SECP256K1_LEAN_FIELD_BOUNDARIES_H
#define SECP256K1_LEAN_FIELD_BOUNDARIES_H

#include <lean/lean.h>

/* Lean noinline preserves Lean IR calls. These declarations also preserve the
   selected arithmetic leaf boundaries during C optimization and LTO. */
#ifdef __cplusplus
extern "C" {
#endif

#define SECP256K1_LEAN_FIELD_NOINLINE __attribute__((noinline))
LEAN_EXPORT SECP256K1_LEAN_FIELD_NOINLINE lean_object* l_Secp256k1_FE_add(lean_object*, lean_object*);
LEAN_EXPORT SECP256K1_LEAN_FIELD_NOINLINE lean_object* l_Secp256k1_FE_neg(lean_object*);
LEAN_EXPORT SECP256K1_LEAN_FIELD_NOINLINE lean_object* l_Secp256k1_FE_sub(lean_object*, lean_object*);
LEAN_EXPORT SECP256K1_LEAN_FIELD_NOINLINE lean_object* l_Secp256k1_FE_subTwice(lean_object*, lean_object*);
LEAN_EXPORT SECP256K1_LEAN_FIELD_NOINLINE lean_object* l_Secp256k1_FE_subSubTwice(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT SECP256K1_LEAN_FIELD_NOINLINE lean_object* l_Secp256k1_FE_negAdd(lean_object*, lean_object*);
LEAN_EXPORT SECP256K1_LEAN_FIELD_NOINLINE lean_object* l_Secp256k1_FE_twice(lean_object*);
LEAN_EXPORT SECP256K1_LEAN_FIELD_NOINLINE lean_object* l_Secp256k1_FE_times3(lean_object*);
LEAN_EXPORT SECP256K1_LEAN_FIELD_NOINLINE lean_object* l_Secp256k1_FE_times4(lean_object*);
LEAN_EXPORT SECP256K1_LEAN_FIELD_NOINLINE lean_object* l_Secp256k1_FE_times8(lean_object*);
/* Package setup uses lp_secp256k1_; direct Lean scratch builds use l_. */
LEAN_EXPORT SECP256K1_LEAN_FIELD_NOINLINE lean_object* lp_secp256k1_Secp256k1_FE_add(lean_object*, lean_object*);
LEAN_EXPORT SECP256K1_LEAN_FIELD_NOINLINE lean_object* lp_secp256k1_Secp256k1_FE_neg(lean_object*);
LEAN_EXPORT SECP256K1_LEAN_FIELD_NOINLINE lean_object* lp_secp256k1_Secp256k1_FE_sub(lean_object*, lean_object*);
LEAN_EXPORT SECP256K1_LEAN_FIELD_NOINLINE lean_object* lp_secp256k1_Secp256k1_FE_subTwice(lean_object*, lean_object*);
LEAN_EXPORT SECP256K1_LEAN_FIELD_NOINLINE lean_object* lp_secp256k1_Secp256k1_FE_subSubTwice(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT SECP256K1_LEAN_FIELD_NOINLINE lean_object* lp_secp256k1_Secp256k1_FE_negAdd(lean_object*, lean_object*);
LEAN_EXPORT SECP256K1_LEAN_FIELD_NOINLINE lean_object* lp_secp256k1_Secp256k1_FE_twice(lean_object*);
LEAN_EXPORT SECP256K1_LEAN_FIELD_NOINLINE lean_object* lp_secp256k1_Secp256k1_FE_times3(lean_object*);
LEAN_EXPORT SECP256K1_LEAN_FIELD_NOINLINE lean_object* lp_secp256k1_Secp256k1_FE_times4(lean_object*);
LEAN_EXPORT SECP256K1_LEAN_FIELD_NOINLINE lean_object* lp_secp256k1_Secp256k1_FE_times8(lean_object*);
#undef SECP256K1_LEAN_FIELD_NOINLINE

#ifdef __cplusplus
}
#endif
#endif
