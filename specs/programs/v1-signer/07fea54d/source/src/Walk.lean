import Lean
open Lean Lean.IR

/-! N0 closure walker: from the C-ABI exports used by ecdsa_sign, follow IR (declMapExt, i.e. what EmitC compiles)
    through fap/pap and constant references; print one JSON object per reachable IR decl. -/

structure WAcc where
  counts : Std.HashMap String Nat := {}
  callees : Array (String × Name) := #[]   -- (kind, target)
  selfTail : Nat := 0
  selfNonTail : Nat := 0

abbrev W := StateM WAcc

def bump (k : String) (n : Nat := 1) : W Unit :=
  modify fun s => { s with counts := s.counts.insert k (s.counts.getD k 0 + n) }

def call (k : String) (c : Name) : W Unit :=
  modify fun s => { s with callees := s.callees.push (k, c) }

def tyName : IRType → String
  | .uint8 => "u8" | .uint16 => "u16" | .uint32 => "u32" | .uint64 => "u64" | .usize => "usize"
  | .float => "float" | .float32 => "float32" | .object => "obj" | .tobject => "tobj" | .tagged => "tagged"
  | .erased => "erased" | .void => "void" | .struct .. => "struct" | .union .. => "union"

def visitExpr (self : Name) (ty : IRType) (e : IR.Expr) : W Unit := do
  match e with
  | .ctor i _ => do
    if i.size == 0 && i.usize == 0 && i.ssize == 0 then bump "ctor.scalar(box)" else bump "ctor"
    if i.ssize > 0 then bump "ctor.withScalars"
    if i.usize > 0 then bump "ctor.withUSize"
  | .reset .. => bump "reset"
  | .reuse _ _ upd _ => bump "reuse"; (if upd then bump "reuse.updtHeader" else pure ())
  | .proj .. => bump "proj"
  | .uproj .. => bump "uproj"
  | .sproj .. => bump ("sproj." ++ tyName ty)
  | .fap c ys => do
    bump "fap"; call "fap" c
    if ys.size == 0 then bump "fap.const"
    if c == self then bump "fap.self"
  | .pap c _ => bump "pap"; call "pap" c
  | .ap .. => bump "ap"
  | .box t _ => bump ("box." ++ tyName t)
  | .unbox _ => bump ("unbox." ++ tyName ty)
  | .lit (.num n) => if ty.isObj then (if n < 2^31 then bump "lit.num.obj.small" else bump "lit.num.obj.big") else bump ("lit.num." ++ tyName ty)
  | .lit (.str _) => bump "lit.str"
  | .isShared _ => bump "isShared"

partial def visit (self : Name) (b : FnBody) : W Unit := do
  match b with
  | .vdecl x ty e k =>
    bump "vdecl"
    -- self tail call: let x := f ys; ret x
    match e, k with
    | .fap c _, .ret (.var y) => if c == self && y == x then modify fun s => { s with selfTail := s.selfTail + 1 }
                                  else if c == self then modify fun s => { s with selfNonTail := s.selfNonTail + 1 }
    | .fap c _, _ => if c == self then modify fun s => { s with selfNonTail := s.selfNonTail + 1 }
    | _, _ => pure ()
    visitExpr self ty e; visit self k
  | .jdecl _ _ v k => bump "jdecl"; visit self v; visit self k
  | .set _ _ _ k => bump "set"; visit self k
  | .setTag _ _ k => bump "setTag"; visit self k
  | .uset _ _ _ k => bump "uset"; visit self k
  | .sset _ _ _ _ ty k => bump ("sset." ++ tyName ty); visit self k
  | .inc _ n c p k => bump (if p then "inc.persistent" else if c then "inc.checked" else "inc.unchecked"); (if n > 1 then bump "inc.n>1" else pure ()); visit self k
  | .dec _ n c p k => bump (if p then "dec.persistent" else if c then "dec.checked" else "dec.unchecked"); (if n > 1 then bump "dec.n>1" else pure ()); visit self k
  | .del _ k => bump "del"; visit self k
  | .case _ _ ty cs => do
    bump ("case." ++ tyName ty); bump "case.alts" cs.size
    for c in cs do visit self c.body
  | .ret _ => bump "ret"
  | .jmp .. => bump "jmp"
  | .unreachable => bump "unreachable"

def jstr (s : String) : Json := Json.str s

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mods := (args.headD "Secp256k1").splitOn ","
  let env ← importModules (mods.toArray.map fun m => { module := m.toName }) {} (trustLevel := 1024) (loadExts := false)
  let roots := args.drop 1
  -- resolve roots: export names -> decl names
  let mut rootDecls : Array Name := #[]
  for r in roots do
    let mut found := false
    for (n, _) in env.constants.toList do
      if getExportNameFor? env n == some r.toName then rootDecls := rootDecls.push n; found := true
    if !found then
      -- maybe a plain decl name
      rootDecls := rootDecls.push r.toName
  let mut seen : Std.HashSet Name := {}
  let mut work := rootDecls.toList
  let mut out : Array Json := #[]
  while !work.isEmpty do
    let n := work.head!
    work := work.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let modName := match env.getModuleIdxFor? n with
      | some i => (env.header.moduleNames[i.toNat]!).toString
      | none => "?"
    let exportName := (getExportNameFor? env n).map toString
    match findEnvDecl env n with
    | none =>
      out := out.push (Json.mkObj [("name", jstr n.toString), ("module", jstr modName), ("kind", jstr "missing")])
    | some d@(.extern f xs ty ext) =>
      let entries := ext.entries.map fun
        | .adhoc b => s!"adhoc:{b}" | .inline b p => s!"inline:{b}:{p}" | .standard b fn => s!"standard:{b}:{fn}" | .opaque => "opaque"
      out := out.push (Json.mkObj [("name", jstr f.toString), ("module", jstr modName), ("kind", jstr "extern"),
        ("arity", toJson xs.size), ("ret", jstr (tyName ty)), ("extern", toJson entries.toArray),
        ("cname", jstr ((exportName.getD (f.mangle)))), ("ir", jstr (toString d))])
    | some d@(.fdecl f xs ty body _) =>
      let ((), acc) := (visit f body).run {}
      for (_, c) in acc.callees do
        if !seen.contains c then work := c :: work
      let counts := acc.counts.toList.map fun (k, v) => (k, toJson v)
      out := out.push (Json.mkObj [("name", jstr f.toString), ("module", jstr modName), ("kind", jstr "fdecl"),
        ("arity", toJson xs.size), ("ret", jstr (tyName ty)),
        ("borrowParams", toJson (xs.filter (·.borrow)).size),
        ("export", match exportName with | some e => jstr e | none => Json.null),
        ("cname", jstr (exportName.getD (f.mangle))),
        ("counts", Json.mkObj counts),
        ("callees", toJson (acc.callees.map fun (k, c) => s!"{k}:{c}")),
        ("selfTail", toJson acc.selfTail), ("selfNonTail", toJson acc.selfNonTail),
        ("ir", jstr (toString d))])
  for j in out do IO.println j.compress
