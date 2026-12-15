import struct, collections, bisect, sys, json
sys.path.insert(0,".")
import dec
dis=dec.load_dis()
maps=[]
for l in open("maps5.txt"):
    p=l.split(); a,b=[int(x,16) for x in p[0].split("-")]; maps.append((a,b,p[1],p[5] if len(p)>5 else "[anon]"))
base=maps[0][0]
S=[(int(l.split()[0],16),l.split()[2]) for l in open("syms.txt")]; ks=[x[0] for x in S]
def region(a):
    for lo,hi,perm,name in maps:
        if lo<=a<hi: return "%s %s+0x%x"%(name.split("/")[-1],perm,a-lo) if name!="[anon]" else "anon[%x-%x]"%(lo,hi)
    return "unmapped"
def sym(a):
    off=a-base
    if 0<=off<0x700000:
        i=bisect.bisect_right(ks,off)-1
        if i>=0 and off-S[i][0]<0x10000: return "%s+0x%x"%(S[i][1],off-S[i][0])
    return region(a)
d=open("trace5.bin","rb").read(); n=len(d)//40
# granule (8-byte) -> thread -> seg -> set of (kind,cls)
G=collections.defaultdict(lambda: collections.defaultdict(set))
first={}
bad=collections.Counter()
for k in range(n):
    fl,ins,vn,vm,vt=struct.unpack_from("<5Q",d,k*40)
    w=fl>>63; seg=fl&1; pc=(fl>>8)&((1<<55)-1)
    R=[0]*32; rn=(ins>>5)&31; rm=(ins>>16)&31; rt=ins&31
    R[rm]=vm; R[rt]=vt; R[rn]=vn
    if rn==31: R[31]=vn
    if (ins&0xffffffe0)==0xd50b7420: res=(vt&~63,64,"W","plain","dc zva")
    else:
        t=dis.get(pc,"?")
        try: res=dec.decode(t,R)
        except Exception as e: bad[t.split()[0]]+=1; continue
        if res is None: bad[t]+=1; continue
    addr,size,kind,cls,mn=res
    for g in range(addr>>3,(addr+size-1)>>3|0+1 if False else ((addr+size-1)>>3)+1):
        G[g][(w,seg)].add((kind,cls,mn,pc))
print("records",n,"decode-fails",bad.most_common(5),file=sys.stderr)
def conc(a,b):  # a=(1,segW) b=(0,segM)
    return not (a[1]==0 and b[1]==1)
out=[]
for g,th in G.items():
    wk=[k for k in th if k[0]==1]; mk=[k for k in th if k[0]==0]
    if not wk or not mk: continue
    hits=[]
    for a in wk:
        for b in mk:
            if not conc(a,b): continue
            for (ka,ca,ma,pa) in th[a]:
                for (kb,cb,mb,pb) in th[b]:
                    if ka=="R" and kb=="R": continue
                    if ca=="sync" and cb=="sync": continue
                    hits.append((a[1],ka,ca,ma,pa,b[1],kb,cb,mb,pb))
    if hits: out.append((g<<3,hits))
print("conflicting granules:",len(out))
byreg=collections.defaultdict(list)
for addr,h in out: byreg[sym(addr).split("+")[0]].append((addr,h))
rows=[]
for r,lst in sorted(byreg.items(), key=lambda x:-len(x[1])):
    cls=collections.Counter()
    for addr,h in lst:
        for x in h: cls[(x[2],x[7])]+=1
    atomic_involved=any(x[2] in("atomic","excl") or x[7] in("atomic","excl") for a,h in lst for x in h)
    print("%-60s granules=%3d atomic=%s classes=%s"%(r[:60],len(lst),atomic_involved,dict(cls.most_common(4))))
    rows.append({"region":r,"granules":len(lst),"atomic_involved":atomic_involved,"examples":[ (hex(a), sym(a), [ (x[3],hex(x[4]),x[8],hex(x[9]),"wseg%d"%x[0],"mseg%d"%x[5]) for x in h[:3]]) for a,h in lst[:4]]})
json.dump(rows,open("z1-conflicts.json","w"),indent=1)
