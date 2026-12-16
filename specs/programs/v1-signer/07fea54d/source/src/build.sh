set -e
F="-O3 -DNDEBUG -std=c11 -fPIC -pthread -Iinclude"
LEANC="lake env leanc"; SYS="-isystem /usr/include -isystem /usr/include/aarch64-linux-gnu"
$LEANC $F -DSECP256K1_LEAN_PREFIX=secp256k1_ $SYS -Wall -Wextra -Werror -c native/context.c -o out/context.o
for c in $(cd .lake/build/ir && find . -name "*.c"); do o=out/obj/$(echo $c | sed "s|^./||; s|/|.|g; s|\.c$|.o|"); $LEANC $F -include native/field_boundaries.h -DLEAN_EXPORTING -c .lake/build/ir/$c -o $o & done; wait
rm -f out/libsecp256k1_lean.a; ar rcs out/libsecp256k1_lean.a out/obj/*.o out/context.o
$LEANC $F -DSECP256K1_LEAN_PREFIX=secp256k1_ $SYS -c n0main.c -o out/n0main.o
$LEANC -o out/n0sign out/n0main.o out/libsecp256k1_lean.a
