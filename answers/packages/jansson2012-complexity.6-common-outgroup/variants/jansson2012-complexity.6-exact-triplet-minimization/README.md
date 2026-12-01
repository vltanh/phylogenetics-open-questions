# Minimum-triplet supertrees in O*(3^n) time

**Verification update (2026-12-01): Partial scope preserved.** The pinned build and all 22 original targets pass; con-ron, NanoDa and Lean accept the solution. The enforcing whole-library audit checks 150 public/private declarations using only the standard three axioms. See [current audit and source fidelity](docs/AUDIT.md). The original manuscript/PDF are retained unchanged; their source-creation verification wording is historical.


Question **`jansson2012-complexity.6`** asks about inferring a rooted tree that
displays the input triplets while introducing as few additional triplets as
possible. This directory improves the recorded exact algorithm from **O*(4^n)
to O*(3^n)**, with **O*(2^n) space** and recovery of an optimal tree. The result
applies to arbitrary consistent triplet inputs. The general approximability
question remains open here.

The contribution applies classical weighted-partition inclusion–exclusion to
the published Aho-component recurrence. It does not claim a new general
inclusion–exclusion technique. See the [paper](docs/paper.pdf), its
[LaTeX source](docs/paper.tex), and the [statement map](docs/theorem-map.md).

**Proof status:** the pinned build, all 22 original targets and 150-declaration enforcing complete-library audit pass. Con-ron, NanoDa and Lean accept the solution. No proof holes occur outside the independent Challenge. Executable checks corroborate the mathematical model; the tree/component interface and algorithmic boundaries below remain explicit. No external submission or human specialist review is claimed.

## Result and scope

For a taxon subset `S`, let `C₁,…,C_c` be its Aho components, including
singletons. A root child is a union `V(B)` of components. Its additive cost is

`opt(V(B)) + choose(|V(B)|, 2) (|S| − |V(B)|)`.

Only proper child subsets are allowed. Bounded-weight partition transforms
evaluate the best component partition in `2^c poly(n)` bit operations. Since
`c ≤ |S|`, summing over all subsets gives

`∑_{S⊆L} 2^{c(S)} ≤ ∑_{S⊆L} 2^{|S|} = 3^n`.

The method computes both the minimum total number of displayed triplets and
the minimum number of additional triplets: their difference is the fixed
input size. The same application gives the minimum-triplet local-consensus
bound `O(k n^3 + 3^n poly(n))` after the published preprocessing.

The formalization uses actual finite component plans and integer polynomials.
It proves coefficient counting, the objective specialization, witness
membership self-reduction, the finite work bound, and equivalence of the
total/additional objectives. The tree-to-component characterization is cited
background, adopted as the mathematical interface. Graph construction,
transform code, bit complexity, and program extraction are not formalized.
This is not an end-to-end verified executable.

## Executable reference implementation

The implementation uses only Python's standard library. Taxa are integers
`0,…,n−1`; `[a,b,c]` denotes `ab|c`.

```sh
python3 checks/minis.py checks/bryant.json
python3 checks/verify.py
python3 checks/check_sources.py
```

The sample returns `(0,(1,2,3,4,5,6));`, with 15 total and 11 additional
triplets. Incompatible inputs are reported as inconsistent.

| Independent check | Scope | Result |
| --- | --- | --- |
| Raw rooted-tree comparison | 301 triplet inputs; all 3,020 rooted nonbinary trees through six taxa available for direct search | Passed |
| General weighted partitions | 300 instances, 3,150 subset comparisons against explicit set partitions | Passed |
| Returned witnesses | Direct triplet containment and objective recomputation | Passed |
| Source correspondence | 22 exact Challenge/Solution signatures; copied definitions; pinned Mathlib; proof-hole scan | Passed, without Lean elaboration |

Every feasible triplet set through four taxa is included. Larger-input
testing is sampled, not exhaustive over all triplet inputs. Recorded outputs
are in [checks/results.json](checks/results.json).

## Palomar package

The directory follows `fischer2025-perfect.3-fixing-taxon-extremum`:

| Path | Contents |
| --- | --- |
| `docs/paper.pdf`, `docs/paper.tex` | Draft paper |
| `docs/theorem-map.md` | Exact statement correspondence and boundaries |
| `docs/research-log.md` | Source search, prioritization, and remaining questions |
| `lean/PartitionIE/` | Concrete weighted-partition identities |
| `lean/TripletMin/` | MinIS objective and finite work bounds |
| `lean/palomar/TripletMin/` | Independent Challenge, Solution, Comparator configuration, v0.4 metadata |
| `lean/scripts/` | Reproducible package synchronization and future axiom audit |
| `checks/` | Raw-input solver, independent checks, source checks, archive builder |
| `submission.zip`, `MANIFEST.sha256` | Standalone submission draft and file fingerprints |

A repository submission uses project path
`jansson2012-complexity.6-exact-triplet-minimization/lean` and metadata
`palomar/TripletMin/formalization.yaml` relative to that project. In the
standalone archive the project path is `lean`. The Challenge imports only
Mathlib and independently repeats the substantive definitions. Its deliberate
`sorry` placeholders are not imported by the Solution.

Lean and Mathlib are pinned to `v4.37.0-rc1`; the manifest records Mathlib
commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Reproduce the pinned compilation with:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/prepare_palomar.py --check
lake env lake comparator --config=palomar/TripletMin/comparator.json
```

These commands were executed in the compilation repair. The saved configuration
checks/integration-evidence/comparator-both.json also runs con-ron. Comparator permits only the standard axioms
`propext`, `Classical.choice`, and `Quot.sound`.

Rebuild the paper with `latexmk -pdf paper.tex` in `docs/`. Rebuild the
archive from this directory with `python3 checks/make_submission.py`.

## Sources and credits

- Jansson, Lemence, and Lingas (2012), [The complexity of inferring a minimally resolved phylogenetic supertree](https://doi.org/10.1137/100811489): original question.
- Jansson, Rajaby, and Sung (2018), [Minimal phylogenetic supertrees and local consensus trees](https://doi.org/10.3934/medsci.2018.2.181): MinIS hardness, component recurrence, and O*(4^n) algorithm.
- Semple (2003), [Reconstructing minimal rooted trees](https://doi.org/10.1016/S0166-218X(02)00250-0): component characterization.
- Björklund, Husfeldt, and Koivisto (2009), [Set partitioning via inclusion–exclusion](https://doi.org/10.1137/070683933): classical algorithmic framework.

The-Anh Vu-Le directed the work. OpenAI ChatGPT agents developed the draft
argument, Lean source, implementation, and packaging, with separate agent
source review. No independent human review or original-author endorsement is
claimed. The generic partition development is shared, under a separate
namespace and copied locally, with the companion draft for
`jansson2012-complexity.1`; each PR is independently usable.

Apache-2.0; see [LICENSE](LICENSE).
