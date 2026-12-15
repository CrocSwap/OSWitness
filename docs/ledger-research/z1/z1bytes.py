import struct, collections, sys
sys.path.insert(0,"."); import dec
dis=dec.load_dis()
LOCS=[0xfffff75bf548,0x28fd4000440,0x28fd4000640,0x28fd4000600,0xfffff7e9b270,0xfffff7e9b268,0xfffff7e9b260]
d=open("trace5.bin","rb").read()
acc=collections.defaultdict(list); wg=set(); vd=[]
for k in range(len(d)//40):
    fl,ins,vn,vm,vt=struct.unpack_from("<5Q",d,k*40); w=fl>>63; seg=fl&1; pc=(fl>>8)&((1<<55)-1)
    R=[0]*32; rn=(ins>>5)&31; rm=(ins>>16)&31; rt=ins&31; R[rm]=vm; R[rt]=vt; R[rn]=vn
    if rn==31: R[31]=vn
    if pc not in dis: vd.append(vn); continue
    try: r=dec.decode(dis[pc],R)
    except Exception: continue
    if r is None: continue
    a,s,kind,cls,mn=r
    if w: wg.update(range(a>>3,((a+s-1)>>3)+1))
    for L in LOCS:
        if a<L+8 and a+s>L: acc[L].append((w,seg,a,s,kind,cls,mn,pc))
for L in LOCS:
    print("LOC %x"%L)
    seen=set()
    for w,seg,a,s,kind,cls,mn,pc in acc[L]:
        key=(w,seg,a,s,kind,cls,mn)
        if key in seen: continue
        seen.add(key); print("   %s seg%d [%x,+%d) %s %s %s"%("W" if w else "M",seg,a,s,kind,cls,mn))
near=sum(1 for v in vd if any(g in wg for g in range((v-64)>>3,((v+64)>>3)+1)))
print("vdso main memops:",len(vd),"with base within 64B of a worker granule:",near)
