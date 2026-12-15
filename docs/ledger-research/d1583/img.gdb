set pagination off
set confirm off
unset environment LINES
unset environment COLUMNS
set startup-with-shell off
catch syscall 277
run
python
import gdb, hashlib, struct, subprocess
inf=gdb.selected_inferior(); pid=inf.pid
exe=open("/home/doug/fleet/sprint/single-thread-1578/signer-single-1578.elf","rb").read()
print("exe-sha256", hashlib.sha256(exe).hexdigest(), "size", len(exe))
# program headers of the file
e_phoff=struct.unpack_from("<Q",exe,0x20)[0]; ph_ent,ph_num=struct.unpack_from("<HH",exe,0x36)
rt=int(gdb.parse_and_eval("(unsigned long)&v1_seal"))
link=int([l.split()[0] for l in subprocess.run(["nm","/home/doug/fleet/sprint/single-thread-1578/signer-single-1578.elf"],capture_output=True,text=True).stdout.splitlines() if l.endswith(" v1_seal")][0],16)
base=rt-link; print("load base %#x"%base)
for i in range(ph_num):
    p_type,p_flags,p_off,p_vaddr,p_paddr,p_filesz,p_memsz,p_align=struct.unpack_from("<IIQQQQQQ",exe,e_phoff+i*ph_ent)
    if p_type!=1: continue
    mem=bytes(inf.read_memory(base+p_vaddr,p_filesz)); f=exe[p_off:p_off+p_filesz]
    diff=sum(1 for a,b in zip(mem,f) if a!=b)
    print("PT_LOAD flags=%s vaddr=%#x filesz=%#x : %s (%d bytes differ)"%("".join(c for c,b in zip("RWX",(4,2,1)) if p_flags&b),p_vaddr,p_filesz,"IDENTICAL" if diff==0 else "DIFFERS",diff))
end
kill
