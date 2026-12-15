set pagination off
set confirm off
set print thread-events off
break __wrap_secp256k1_ecdsa_sign
catch syscall 277
run < /dev/null > /dev/null
echo === STOP 1 ===\n
info threads
thread apply all bt 6
continue
echo === STOP 2 ===\n
info threads
thread apply all bt 6
continue
echo === STOP 3 ===\n
info threads
thread apply all bt 4
kill
quit
