set pagination off
set confirm off
set print thread-events off
catch syscall 22
break __wrap_secp256k1_ecdsa_sign
run < /dev/null > /dev/null
echo === epoll_pwait entry: epfd maxevents timeout sigmask ===\n
p/x $x0
p $x2
p (int)$x3
p/x $x4
delete 1
continue
echo === at sign: per-task SigBlk ===\n
python import gdb,glob; pid=gdb.selected_inferior().pid; [print(t.split("/")[-1], [l.strip() for l in open(t+"/status") if l.startswith(("SigBlk","Seccomp","NoNewPrivs"))]) for t in sorted(glob.glob(f"/proc/{pid}/task/*"))]
kill
quit
