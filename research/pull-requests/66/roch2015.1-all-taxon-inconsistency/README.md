# A sharp parsimony gap at every taxon count

Question **roch2015.1** asks whether the Roch–Steel inconsistency construction for
unpartitioned concatenated maximum likelihood extends beyond six taxa. This draft
gives an all-taxon mathematical argument and a stronger uniform local comparison.

For arbitrary rooted binary subtrees `C` and `D`, each having at least two leaves,
compare the two unrooted resolutions `Z = aC | bD` and `Y = ab | CD`. The first-order
Ewens parsimony gap, true resolution minus competing resolution, satisfies

\[
\gamma(C,D)\ge 1/60.
\]

The constant is sharp for two cherries and independent of both subtree sizes and
shapes. There is such a pair on every `n ≥ 6` leaves. Combining the new comparison
with the arbitrary-taxon likelihood and concentration estimates of Roch–Steel
(2015, Claims 1–6) establishes their proposed extension: for every fixed `n ≥ 6`
and symmetric `r`-state model with integer `r ≥ 2`, a species tree makes the true
topology absent from every unpartitioned concatenated ML optimum with probability
tending to one, uniformly over the common number of sites per locus. Mutation and
species-branch thresholds may depend on `n` and `r`.

## Deliverables

| File | Content |
| --- | --- |
| [docs/paper.pdf](docs/paper.pdf), [docs/paper.tex](docs/paper.tex) | Draft paper and complete mathematical argument |
| [lean/ConcatenationNNI](lean/ConcatenationNNI) | Six Lean modules from actual finite tree/Fitch enumerations to the sharp integral bound and scalar likelihood transfer |
| [lean/palomar/ConcatenationNNI](lean/palomar/ConcatenationNNI) | Independent Challenge, exact-statement Solution, Comparator configuration, v0.4 metadata |
| [theorem-map.json](theorem-map.json) | Paper-to-Lean map for all 30 submission targets |
| [checks/verify.py](checks/verify.py), [checks/results.json](checks/results.json) | Independent exact-rational tree and character checks |
| [docs/RESEARCH.md](docs/RESEARCH.md) | Sources, approaches, corrections, and remaining work |
| [submission.zip](submission.zip), [submission-manifest.json](submission-manifest.json) | Deterministic submission archive and file hashes |

The layout follows `fischer2025-perfect.3-fixing-taxon-extremum`.

## Exact formal scope and review status

**Source-reviewed Lean draft; uncompiled.** The Lean statements and their proof
arguments were reviewed against the numbered deterministic paper results. No Lean
compiler, kernel axiom audit, Comparator, or NanoDa execution is claimed. No person
has reviewed the draft line by line. The library and Solution have zero source
occurrences of proof admissions or project axioms. The Challenge contains exactly
30 intentional proof holes.

The formal development begins with binary tree constructors, enumerates independent
leaf states, calculates the actual number of Fitch unions, and proves its compressed
recurrence. It proves the general four-subtree NNI identity, the biased-Bernoulli
comparison, the sharp `1/60` integral bound, and the all-taxon witness. It also proves
a numerical theorem that turns explicit likelihood/parsimony inequalities into a
strict likelihood gap.

The classical equality of Fitch unions with minimum parsimony cost, the coalescent
interpretation of the Ewens coefficient, and the stochastic likelihood/concentration
estimates are **cited mathematical inputs outside this Lean development**. Section 6
of the paper applies those inputs to derive the all-taxon MSC conclusion; it is not
presented as an end-to-end Lean theorem. The transfer theorem retains its numerical
inequalities as explicit hypotheses, and does not encode the desired conclusion in
an assumed abstract “inconsistency” proposition.

The independent checks passed all 81 root-state tuples, 48 attached-shape pairs,
32,304 binary characters scored independently by minimum-extension dynamic
programming and Fitch, 4,250 profile cases, and ten larger exact integrals. Finite
Ewens sums agree with the beta-integral formula. These checks corroborate the
arguments and do not replace unrestricted proofs or compiler replay.

## Reproduce source and arithmetic checks

From this directory:

```sh
python checks/verify.py --output checks/results.json
python lean/scripts/sync_submission.py --check
python lean/scripts/audit_source.py
python checks/build_submission.py
```

The source audit checks identical Challenge definitions, identical library/Challenge/
Solution signatures, target coverage, source admissions, and toolchain/dependency
pins. The archive builder excludes caches and TeX intermediates, records per-file
SHA-256 hashes, normalizes ZIP metadata, and checks every archived byte.

## Optional formal replay after this draft

The toolchain is `leanprover/lean4:v4.37.0-rc1`; Mathlib is pinned to
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8` in the manifest.

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
```

Then run Comparator with `palomar/ConcatenationNNI/comparator.json`; its configuration
requests NanoDa and permits only `propext`, `Quot.sound`, and `Classical.choice`.
The independent Challenge imports only Mathlib. The Solution imports the project
library and restates all target types exactly. Build or elaboration repairs may be
needed because this draft has not been compiled. The package has not been submitted
to Palomar.

For a normal TeX Live installation, build the paper by running `pdflatex paper.tex`
twice from `docs/`.

## Credits and sources

The-Anh Vu-Le directed the work. OpenAI Codex agents developed and cross-reviewed
the arguments, source, tests, and manuscript. The source authors were not contacted.
Primary references are listed in the paper and [docs/RESEARCH.md](docs/RESEARCH.md).
Repository license: Apache-2.0.
