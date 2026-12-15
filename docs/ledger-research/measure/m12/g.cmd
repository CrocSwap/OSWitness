set pagination off
set confirm off
set print thread-events off
catch syscall 435
catch syscall 22
run < /dev/null > /dev/null
echo === clone3 (main thread) ===\n
bt 20
continue
echo === epoll_pwait ===\n
info threads
thread apply all bt 20
kill
quit
