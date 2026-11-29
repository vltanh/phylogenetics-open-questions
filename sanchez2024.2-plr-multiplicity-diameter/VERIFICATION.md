# Verification record

Checked on 2026-11-29 with Lean `v4.37.0-rc1` and Mathlib commit
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

## Native proof checking: passed

Every mathematical module was compiled with the pinned Lean compiler and
`-DautoImplicit=false`. This includes the arbitrary-arity capacity bound,
general ancestral-map geometry, actual LCA matching, graft admissibility and
costs, all-species exact diameter, binary/same-topology attainment, threshold
example, and both size maxima. The final umbrella, separate Challenge and
Solution, and axiom audit were compiled again after all 15 targets were added.

`checks/native-audit.txt` records the final package compilation and axiom
output. All targets and audited model/construction lemmas depend only on
`propext`, `Classical.choice`, and `Quot.sound`. No `sorryAx`, compiler-trust
axiom, or custom axiom occurs in the solution. The finite cutoff certificate
uses `decide +kernel`; it does not substitute an external computation for a
proof term.

Only `palomar/PLRDiameter/Challenge.lean` contains holes: fifteen intentional
theorem placeholders. The Solution does not import Challenge.

The direct local builds used a pre-existing dependency cache and a separate
temporary output directory. This avoided rebuilding shared Mathlib files.
The package itself pins the compiler, dependency revisions, and
`autoImplicit=false`; it contains no machine-specific cache paths.

## Statement and definition boundary: passed

`python lean/scripts/verify_statements.py` checked all 15 Challenge/Solution
target signatures for exact source equality after whitespace normalization.
It also followed the Challenge's local imports and checked that its seven
shared definition modules contain no named theorem, axiom, or hole:

- `Defs`, `SpeciesDefs`, and `RootifyDefs`;
- `MetricDefs`, `StructureDefs`, `CutoffDefs`, and `HeightDefs`.

Challenge imports only these pure definition modules. The mathematical proof
modules are imported only by Solution. This gives both sides the same
inductive definitions, instance declarations, and generated auxiliary names,
while withholding the result proofs from Challenge. The source check is
additional consistency evidence; it does not replace a kernel or Comparator.

Every numbered paper claim has an explicit target. The paper's table includes
the binary/same-topology clause, the one-species case, both directed and
symmetric inequalities, the independent-weight threshold, and both size
maxima. The native model-alignment lemmas additionally verify singleton LCA
matching, zero leaf costs, the internal-species condition for speciation, and
existence of actual matchings on comparable trees.

## Independent executable checks: passed

`python checks/verify.py` independently reconstructed and checked 196
nonempty profiles across five species shapes. For every profile it checked
unique genes, species assignments, ancestral maps, speciation separation,
binary topology, actual LCA correspondences, and the exact attaining path and
label costs. It also checked both directed cutoff costs `(0,2)` and `(1,1)`,
the symmetric costs `(1,3)`, and exact evaluation with a `10^100` multiplicity.
These finite checks supplement the general proof; they do not establish it.

The Python evaluator and its stated operation count are outside the Lean
kernel. Lean verifies the recurrence identities and the mathematical formulas.

## Paper: passed

The final LaTeX source builds to a seven-page PDF. Cross-references and
citations resolve, with no overfull/underfull boxes or LaTeX warnings. Every
page was rendered and visually checked, including the three formula settings,
threshold example, and 15-target alignment table.

## Local Comparator: blocked by environment

The final configuration was attempted with the documented command:

```sh
cd lean
lake env lake comparator --config=palomar/PLRDiameter/comparator.json --json
```

Dependency resolution succeeded. The sandbox failed before building Challenge:

```text
bwrap: loopback: Failed to create NETLINK_ROUTE socket: Operation not permitted
```

The exact machine-readable result is `checks/comparator-local.json`.
Comparator marked Challenge build as failed and the remaining build,
export, statement comparison, axiom comparison, Lean-kernel, and NanoDa stages
as skipped. No sandbox protections were disabled.

**No successful local Comparator or NanoDa result is claimed.** The supplied
configuration requests all fifteen statements, standard axioms only, and
NanoDa checking on a supported runner. Native Lean checking and the source
boundary checks above passed independently of this environmental limitation.

## Review limits

The source model, mathematics, and paper alignment were reviewed by parallel
AI agents. No independent human review, source-author endorsement, publication,
or Palomar submission/acceptance is claimed. The result settles the three
diameter settings only in the stated coefficient range; `alpha<1/2` remains
open here.
