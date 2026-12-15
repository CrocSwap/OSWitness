# DRF-SC citation check for `OSWitness.Deploy.DrfScAArch64` (boss priority item, D1558)

**Ledger claim (premises.tsv):** "Published Arm DRF-SC result for the AArch64 memory model (Arm ARM DDI 0487
chapter B2; Alglave et al. / Pulte et al., 'Simplifying ARM concurrency …', POPL 2018, which proves DRF-SC for
ARMv8)". Sync set: LDAR/STLR (B/H), LDAXR/STLXR (+P), LSE CAS/CASP/SWP/LD<op> with A and/or L.

## Verdict: the cited paper does not prove DRF-SC

**Pulte, Flur, Deacon, French, Sarkar, Sewell, POPL 2018** (PACMPL 2 POPL Art. 19, doi 10.1145/3158107). I read the
full text of the accepted version (Cambridge repository 1810/274172) with `pdftotext`:
- The text has **0 occurrences** of "DRF", "data race", "race-free" or "sequential consisten(cy)".
- **Main theorem, Thm 8.1 (§8):** "Let x = (po, co, rf, rmw) be a finite candidate execution of ARMv8-axiomatic for
  a given program P. The execution x is valid under ARMv8-axiomatic if and only if there exists a valid finite trace
  t of Flat-operational for the program P such that (po_t, co_t, rf_t, rmw_t) = (po, co, rf, rmw)." It is a hand
  proof; the separate proof document is `cl.cam.ac.uk/~cp526/TopFlatProof.pdf`.
- **Scope (§1 "Caveats", §5):** the proof covers "the intersection of the two" models, for "finite executions".
  The axiomatic model covers LDAPR and the v8.1 atomic RMWs (LSE), but "**they are not in the operational model**",
  so the equivalence does not cover LSE or LDAPR. Neither model handles mixed-size accesses together with the
  axiomatic model. The operational model "can deadlock" for memory accesses or barriers between exclusive pairs,
  extra dependencies on the store-exclusive, or a pair with different addresses.
- It therefore gives the ARMv8 MCA axiomatic model and its operational equivalent. It is a **base** for a DRF-SC
  proof, but it is not one.

**Arm ARM DDI 0487, chapter B2** (the architectural memory model, the cat model of Alglave et al.): I could not
check the full text here. To my knowledge B2 defines the model (Ordered-before, External visibility, Atomic axioms)
and states **no** DRF-SC theorem (inferred). "Armed Cats" (Alglave, Deacon, Grisenthwaite, Hacquard, Maranget,
TOPLAS 43(2) 2021, doi 10.1145/3458926) is the published account of that model. The search found no DRF-SC
statement in its abstract (inferred: full text not checked).

## The closest published, mechanised result

**Watt, Pulte, Podkopaev, Barbier, Dolan, Flur, Pichon-Pharabod, Guo, "Repairing and Mechanising the JavaScript
Relaxed Memory Model", PLDI 2020** (arXiv 2005.10554; full text read):
- **Thm 6.1 (Coq `internal_sc_drf`):** "All well-formed, valid, data-race-free executions in the revised JavaScript
  model are sequentially consistent." The race is defined as in C++11: overlapping accesses, at least one write,
  not both same-range SC atomics, and unordered by hb (§3.2, Fig. 7).
- **Thm 6.2 (Coq `jsmm_compilation`):** "The compilation scheme from the revised JavaScript model to (mixed-size)
  ARMv8 is correct." The scheme maps SC accesses to **LDAR/STLR** and Unordered accesses to plain LDR/STR (§3.1). The
  proof assumes all accesses are aligned (typed arrays) and uses the IMM proof style. Thm 6.3 covers the uni-size
  model.
- **Composition (6.2 then 6.1):** a program whose conflicting accesses are either hb-ordered or both same-range
  LDAR/STLR has only SC behaviours on (mixed-size, aligned) ARMv8-axiomatic. This is a DRF-SC statement for ARMv8 with
  the sync set **{LDAR, STLR} only**, under the JS race definition.
- **Not covered by it:** LDAXR/STLXR exclusives (acquire-release exclusive pairs), LSE CAS/CASP/SWP/LD<op>, LDAPR,
  DMB-only synchronisation. hb-ordering comes from the JS model's synchronises-with relation (SC atomics), not
  from exclusives.

**IMM, Podkopaev, Lahav, Vafeiadis, POPL 2019** (doi 10.1145/3290382, Coq): proves compilation correctness to
ARMv8 for fragments of C11/RC11 **without SC and non-atomic accesses** (search result; full text not read).
**Moiseenko et al., ECOOP 2020** (arXiv 1911.06567) adds SC accesses to IMM (not read). A RC11 DRF-SC theorem
(Lahav et al., PLDI 2017) composed with an RC11→ARMv8 mapping proof would be another route (inferred; not checked).

## What the ledger row should say (proposal for boss/Doug; not changed by me in substance)

1. Replace "Pulte et al. POPL 2018 proves DRF-SC for ARMv8" with: the ARMv8 MCA axiomatic model (Arm ARM B2;
   Pulte et al. 2018 Thm 8.1 gives its operational equivalent), plus the published mechanised DRF-SC route of
   Watt et al. 2020, Thm 6.1 + Thm 6.2, which covers the LDAR/STLR sync set only.
2. Either **narrow the sync set** to LDAR/STLR (B/H/W/X), which the signer's measured handshake uses (STLR at
   0x13050c, LDAR at 0x13059c), or keep LDAXR/STLXR/LSE as **trusted beyond any published proof**. That second
   option is Doug's call, and the row should say it explicitly.
3. The premise's race notion ("adjacency in an SC run", A-F7b) differs from Watt's hb-based race over all
   candidate executions. The standard equivalence (DRF-SC over SC runs ⇔ no hb-race) holds for these models
   (inferred), but the correspondence must be argued, or proved in the D1556 upgrade.

Sources: Pulte et al. accepted PDF (repository.cam.ac.uk/handle/1810/274172), project page
cl.cam.ac.uk/~pes20/armv8-mca; Watt et al. arxiv.org/abs/2005.10554; IMM plv.mpi-sws.org/imm; Moiseenko et al.
arxiv.org/abs/1911.06567; Armed Cats doi 10.1145/3458926.
