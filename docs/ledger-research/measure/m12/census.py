import re,sys
for i in range(1,11):
    L=open(f"f{i}.st").read().splitlines()
    pids=[]; 
    for l in L:
        p=l.split()[0]
        if p not in pids: pids.append(p)
    main,kids=pids[0],pids[1:]
    cl=sum(1 for l in L if re.search(r"\b(clone3?|fork|vfork)\(",l))
    k=kids[0]; ks=[l for l in L if l.startswith(k+" ")]
    names=[re.sub(r"^<\.\.\. (\w+) resumed>.*",r"\1",x.split(None,2)[2]).split("(")[0] for x in ks]
    ep=[j for j,n in enumerate(names) if n.startswith("epoll_pwait")]
    after=[n for n in names[ep[0]+1:] if n not in("epoll_pwait","+++ exited with 0 +++")] if ep else ["NO EPOLL"]
    wake=[l for l in L if l.startswith(main+" ") and re.search(r"(write|writev)\((6|7|8)[,<]",l)]
    seal=[j for j,l in enumerate(L) if "seccomp(" in l]; epi=[j for j,l in enumerate(L) if l.startswith(k+" ") and "epoll_pwait(" in l]
    print(f"run {i}: threads {len(pids)} clone* {cl}; child syscalls {len(set(names))} kinds, after epoll_pwait: {after or none}; main writes to loop fds: {len(wake)}; child parked before seal: {epi[0]<seal[0]}")
