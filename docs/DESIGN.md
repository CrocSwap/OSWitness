# Contract and deployment boundaries

A contract describes entry to the kernel, the permitted changes to user state, and the requirements on resumption. A deployment supplies a particular OS, CPU placement, environmental constraints and run predicate. Neither side chooses an executable.

## Dependency direction

* Machine exposes entry and resume events over the architectural state. Chip relates the deployment CPU set to the architecture profile.
* Contract defines the kernel interface, ownership, effects, signals and observation laws. Linux supplies a kernel instance and its row proofs. Model satisfiability alone does not establish that a deployment follows a trace.
* Deploy adds launch and observer policies. The recorded cycle projection belongs to the deployment. The memory-model result applies at that projection with its trace, execution and coverage hypotheses.
* Standard supplies OS and deployment laws. DeployTies connects deployment entries to their typed meanings and positive and negative checks. Proofs that apply the contract to a call or image live downstream.

A caller supplies the launch path and footprint. The launch constraint does not identify the executable. The memory model distinguishes mapped content from residency, including the period during which a page is faulted in. A permission check is separate from reading that content.

## Evidence

Each Linux ledger row is keyed by its qualified clause. A citation of the form
`[v0.2/table/clause/index]` identifies a field in the corresponding archived TSV by the same clause and a zero-based field index. These records include mixed deployment evidence that must remain outside the source tree. The evidence kind and historical verdict apply to that archived scope. They do not grant approval to another build or host.

Use `python3 -I tools/verify_evidence.py ARCHIVE_ROOT` with the v0.2 ledger bundle in its original relative layout. The command verifies the complete bundle digest, each citation and its verdict. Add `--show QUALIFIED_CLAUSE` to inspect the archived fields locally. Keep the output outside the checkout.

The source probes in docs can be run separately to investigate kernel behavior. A launch check may observe the same value before and after execution without proving it held continuously. The remaining trust obligation belongs in the deployment record.

Include deploy/hosts/gb10/premises.tsv from the same v0.2 archive. The premises key is the deployment ID. Field 3 preserves the original statement and field 5 the evidence. For instance, use `--show D-VHE` to review the original analysis and compare it to the current profile. The new wording and locks require ordinary review and signing.

Before building, run `python3 -I tools/generate.py` on the deployment host. This creates local sources below .lake/osw and checks the pinned digests for the canonical CPU view and kernel text. Replay with `--check` before admission. The CPU view is measured at EL0. Its physical processor slots are separately checked against the chip profile. The kernel text is read from the generating process, decoded as little-endian words and checked for the five paired-load retry windows. Keep the generated sources and receipt local.
