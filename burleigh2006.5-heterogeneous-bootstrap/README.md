# Heterogeneous models in supertree bootstrapping

**Question:** `burleigh2006.5` (2006).

**Result status:** **Claimed (answered in literature)**.

**Formal status:** source-reviewed, uncompiled Lean proof draft.

The requested use of gene-specific models in supertree bootstrapping was already
implemented by [McCann et al. (2008)](https://doi.org/10.1186/1471-2148-8-312)
and, for stratified bootstrap profiles, [Katz et al. (2012)](https://doi.org/10.1093/sysbio/sys026).
This package records that literature answer and gives an exact finite-law audit.
It does **not** claim a newly invented bootstrap method.

The [paper](docs/paper.pdf) proves that independently resampling each locus and
applying its own model-based estimator is exactly equivalent to sampling from its
exact tree profile before applying the same supertree rule. Loci can have different
alphabets, alignment lengths, tree state spaces, taxon sets, and model families.

For profile errors `delta_i` measured in total variation, every conditional clade
support changes by at most

```
1 - product_i (1 - delta_i).
```

This sharp product bound is credited to established total-variation theory
([Kontorovich 2012, Lemma 2.2 and Corollary 4.1](https://www.cs.bgu.ac.il/~karyeh/mark-conc2.pdf)).
The bound is attained by explicit Bernoulli profiles and an all-zero-complement
event. Intervals require specified valid profile-error budgets; they do not assert
frequentist confidence coverage or consistency of a phylogenetic estimator.

## Run

```sh
python tools/profile_support.py examples/mixed_models.json
python checks/verify.py
python lean/scripts/sync_targets.py --check
python checks/package.py --check
```

The calculator takes supplied finite profiles and additive candidate costs and
returns exact support with a uniform tie rule. It does not fit the substitution
models listed in input metadata. The number of reachable cost vectors can grow
exponentially; `--max-states` sets a hard budget.

The illustrative input has supports `4/9`, `11/24`, `7/72` and sensitivity radius
`89/320`. Its rational profiles are synthetic, not observations from cited studies.

## Deliverables and verification

- `docs/paper.tex`, `docs/paper.pdf`: five numbered finite-probability statements
  with explicit literature credits and a paper-to-Lean map.
- `lean/HeterogeneousBootstrap/`: complete proof source without admissions or
  new axioms; arbitrary finite dependent types represent heterogeneous loci.
- `lean/palomar/HeterogeneousBootstrap/`: independent Challenge, matching Solution,
  Comparator configuration, and official v0.4 metadata; 13 public targets.
- `checks/verify.py`: independent exact enumeration checks the finite laws and
  executable convolution, with sharpness and boundary cases.
- `RESEARCH.md`, `VERIFICATION.md`, `STATUS.md`: audit, proof boundary, and results.
- `submission.zip`, `MANIFEST.sha256`, `submission.zip.sha256`: reproducible
  submission package. Project path is `burleigh2006.5-heterogeneous-bootstrap/lean`.

Lean, its kernel, the prospective axiom audit, Comparator, and NanoDa were **not
executed**. No external Palomar submission or acceptance is claimed. The supplied
code establishes finite mass identities, not formal correctness of upstream
phylogenetic software or the Python program.

Only this question directory is proposed. Its status is a literature resolution,
not an original biological or statistical discovery. See [STATUS.md](STATUS.md).

## License and credits

Apache-2.0. The-Anh Vu-Le directed the work; OpenAI Codex generated the literature
audit, mathematical exposition, Lean draft, and exact checker. The cited authors
were not contacted and no author endorsement is claimed.
