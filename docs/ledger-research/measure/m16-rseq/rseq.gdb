set pagination off
set confirm off
catch syscall 293
commands
silent
python
import gdb
a=int(gdb.parse_and_eval("$x0"))
print("RSEQ_REG addr=%#x len=%d" % (a, int(gdb.parse_and_eval("$x1"))))
gdb.execute("watch -l *(long*)%d" % (a+8))
end
continue
end
catch syscall 277
commands
silent
python print("SECCOMP rseq_cs now", gdb.parse_and_eval("$_rseqcs") if False else "")
continue
end
run
info watchpoints
quit
