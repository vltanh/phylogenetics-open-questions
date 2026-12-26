# When mutation can and cannot be omitted from SNAPP

**Current verification (2026-12-01): Partial scope retained.** All 23 original targets pass the full pinned build and actual con-ron/NanoDa/Lean checks. The enforcing audit checks 168 public/private/generated declarations using only Lean’s standard three axioms. [Audit](docs/AUDIT.md) · [Source fidelity](checks/source-fidelity.json) · [Portable evidence](checks/integration-evidence) · [Deterministic archive](submission.zip).


**Question:** [`snapp.2`](https://doi.org/10.1093/molbev/mss086), Bryant et al. (2012), p. 1927.  
**Status:** partial theoretical answer; no claim that the general misspecified SNAPP estimator is consistent or inconsistent.

This package explains why mutation omission can preserve low-order topology information and gives an exact limitation that survives SNP ascertainment.

## Results

1. **All triples can be identical.** Under symmetric binary mutation and a molecular clock, pairwise mismatch probabilities form a hierarchy on the species tree. Assigning edge survival `child mismatch / parent mismatch` and changing the root beta distribution reproduces every pair. Complement symmetry then reproduces every three-allele marginal, using the same parameters for all pairs/triples and any number of taxa.
2. **Four alleles can distinguish the models.** On a four-species star, let `r` be the root spin variance and `t` the squared mutation attenuation. Pair and fourth moments are `q = t r` and `u = 3 t² r²/(1+2r)`. The pair-matched no-mutation model has strictly larger fourth moment whenever `0 < r,t < 1`.
3. **Exact boundary for polymorphic SNPs.** The conditional star law is representable by a proper symmetric beta-root no-mutation star exactly when
   ```text
   F(r,t) = (1+2r)(1−4tr) + 9t²r² > 0.
   ```
   A violation `F < 0` is possible for some `0 < t < 1` **if and only if `r > 5/8`**. When a proper fit exists, its root variance is unique and has a closed formula.
4. **Exact counterexample.** At `r=t=3/4`, a specified singleton pattern has probability `397/10240`; a specified doubleton has `163/10240`. Every no-mutation symmetric beta-root star requires `singleton ≤ 2 × doubleton`, but the example exceeds this by **`71/10240`**. Dividing by the polymorphic-site normalizer preserves the violation. Equal pairwise mismatches force any alternative no-mutation topology to collapse its internal drift edges, so a different such topology cannot repair this exact law.

## Files and verification

- `docs/paper.tex` / `docs/paper.pdf`: manuscript, precise assumptions, derivation and theorem correspondence.
- `lean/SnappBoundary/`: definitions and all 23 original theorem proofs, compiled and kernel-checked.
- `lean/palomar/SnappBoundary/`: standalone Challenge/Solution with exactly synchronized definitions, comparator configuration and metadata.
- `checks/verify.py`: independent exact beta-moment expansion of all 16 quartet patterns and all their one-, two-, and three-allele marginals; 561 rational parameter configurations.
- `checks/package.py`: deterministic standalone-source and submission-archive generation.
- `PALOMAR_SUBMISSION.md`: submission steps and verification boundary.

```bash
python checks/package.py
python checks/verify.py
```

The pinned build and all 23 original targets pass. The enforcing whole-library audit and actual con-ron, NanoDa and Lean checks pass; [current evidence and scope](docs/AUDIT.md). The proof library and Solution contain no placeholders or custom axioms; the Challenge's 23 holes are intentional specifications.

The formalization proves the finite site-pattern and moment algebra. The standard Kingman-coalescent construction, Wright–Fisher duality, beta-moment integration, logarithmic realization of drift lengths, and graph-level existence of pair witnesses are not formalized. The manuscript states these boundaries explicitly. Independent exact calculations check the beta-moment bridge. No independent human review or exhaustive novelty certification is claimed.

## Remaining question

The full no-branch-mutation SNAPP likelihood on strictly resolved trees, including its best-fitting topology and posterior behavior, remains open here. Asymmetric mutation, arbitrary root distributions, and ascertainment on a larger taxon set require separate treatment. The source's entire open-ended question is not marked solved.
