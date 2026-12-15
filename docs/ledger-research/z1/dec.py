import struct, re, sys, collections
REC=280
def load_dis():
    dis={}
    for l in open("dis.txt"):
        p=l.split(":\t",1)
        if len(p)==2:
            try: dis[int(p[0],16)]=p[1].split("//")[0].split(" <")[0].strip()
            except: pass
    return dis
def reg(R,name):
    name=name.strip()
    if name in ("sp","wsp"): return R[31]
    if name in ("xzr","wzr"): return 0
    k=int(name[1:]); v=R[k]
    return v & 0xffffffff if name[0]=="w" else v
def rsize(r):
    r=r.strip(); c=r[0]
    return {"x":8,"w":4,"q":16,"d":8,"s":4,"h":2,"b":1}.get(c,8)
SYNC={"ldar","ldarb","ldarh","stlr","stlrb","stlrh"}
def decode(txt,R):
    """returns (addr,size,kind) kind in R,W,RW ; sync flag"""
    m=txt.split(None,1); mn=m[0]; ops=m[1] if len(m)>1 else ""
    if mn==".word":
        w=int(ops,0)
        if w==0x38401424: return (R[1],1,"R","plain","ldrb.post")
        if w==0x38001464: return (R[3],1,"W","plain","strb.post")
        return None
    if mn.startswith(("prfm","prfum")): return None
    br=re.search(r"\[([^\]]*)\](!?)(?:,\s*#(-?(?:0x)?[0-9a-f]+))?",ops)
    if not br: raise ValueError("noaddr "+txt)
    inside=[s.strip() for s in br.group(1).split(",")]
    post=br.group(3) is not None
    base=reg(R,inside[0]); off=0
    if len(inside)>=2 and not post:
        x=inside[1]
        if x.startswith("#"): off=int(x[1:],0)
        else:
            iv=reg(R,x); sh=0; ext=""
            if len(inside)>=3:
                e=inside[2].split(); ext=e[0]; sh=int(e[1][1:]) if len(e)>1 else 0
            if ext=="sxtw": iv=iv-(1<<32) if iv&0x80000000 else iv
            elif ext=="uxtw": iv&=0xffffffff
            off=iv<<sh
    addr=(base+off)&0xffffffffffffffff
    regs=[r for r in re.split(r",\s*",ops.split("[")[0]) if r]
    first=regs[0] if regs else "x0"
    if mn in ("ldp","stp","ldnp","stnp","ldpsw","ldxp","stxp","ldaxp","stlxp"): size=2*(4 if mn=="ldpsw" else rsize(first if mn[:3]!="stx" and mn[:4]!="stlx" else regs[1]))
    elif mn.endswith("b") and not mn.startswith(("ldp","stp")): size=1
    elif mn.endswith("h"): size=2
    elif mn.startswith("ldrsw") or mn.startswith("ldursw"): size=4
    elif mn.startswith(("cas","swp","ld")) and mn[:3] in ("cas","swp") or re.match(r"ld(add|clr|eor|set|smax|smin|umax|umin)",mn):
        size=rsize(regs[-1] if regs else "x0") if not mn.startswith("casp") else 2*rsize(regs[0])
    elif mn.startswith(("stxr","stlxr")): size=rsize(regs[1])
    else: size=rsize(first)
    atomic = mn.startswith(("cas","swp")) or re.match(r"ld(add|clr|eor|set|smax|smin|umax|umin)",mn) is not None
    if atomic: kind="RW"
    elif mn.startswith(("st",)): kind="W"
    else: kind="R"
    excl = mn.startswith(("ldxr","ldaxr","stxr","stlxr","ldxp","ldaxp","stxp","stlxp"))
    sync = mn in SYNC
    cls = "sync" if sync else "atomic" if atomic else "excl" if excl else "plain"
    return addr,size,kind,cls,mn
def records(fn):
    d=open(fn,"rb").read()
    for i in range(len(d)//REC):
        rec=struct.unpack_from("<35Q",d,i*REC)
        R=list(rec[2:33])+[rec[33]]
        yield rec[0],rec[1],R,rec[34]
if __name__=="__main__":
    dis=load_dis(); out=collections.defaultdict(set); fails=collections.Counter(); n=0
    acc=[]
    for pc,ins,R,step in records(sys.argv[1]):
        t=dis[pc]
        try: r=decode(t,R)
        except Exception as e: fails[t.split()[0]]+=1; continue
        if r is None: fails[t]+=1; continue
        acc.append((pc,)+r+(step,))
    print("decoded",len(acc),"fails",fails.most_common(5))
    import pickle; pickle.dump(acc,open(sys.argv[2],"wb"))
