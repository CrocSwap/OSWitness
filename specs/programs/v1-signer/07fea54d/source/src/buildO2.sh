set -e
F="-O2 -DNDEBUG -std=c11 -fPIC -pthread -Iinclude"
LEANC="lake env leanc"; SYS="-isystem /usr/include -isystem /usr/include/aarch64-linux-gnu"
$LEANC $F -DSECP256K1_LEAN_PREFIX=secp256k1_ $SYS -Wall -Wextra -Werror -c native/context.c -o outO2/context.o
for c in $(cd .lake/build/ir && find . -name "*.c"); do o=outO2/obj/$(echo $c | sed "s|^./||; s|/|.|g; s|\.c$|.o|"); $LEANC $F -include native/field_boundaries.h -DLEAN_EXPORTING -c .lake/build/ir/$c -o $o & done; wait
rm -f outO2/libsecp256k1_lean.a; ar rcs outO2/libsecp256k1_lean.a outO2/obj/*.o outO2/context.o
$LEANC $F -DSECP256K1_LEAN_PREFIX=secp256k1_ $SYS -c n0main.c -o outO2/n0main.o
$LEANC -o outO2/n0sign outO2/n0main.o outO2/libsecp256k1_lean.a
