set pagination off
set confirm off
set print thread-events off
catch syscall 48
run < /dev/null > /dev/null
x/s $x1
bt 12
continue
x/s $x1
continue
x/s $x1
continue
x/s $x1
continue
x/s $x1
kill
quit
