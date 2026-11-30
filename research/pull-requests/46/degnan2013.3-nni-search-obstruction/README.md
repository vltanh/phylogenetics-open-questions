# Exact certificates for NNI search failure

**Question:** [degnan2013.3](../questions.tsv), from Degnan, *Anomalous Unrooted Gene Trees* (2013), DOI [10.1093/sysbio/syt023](https://doi.org/10.1093/sysbio/syt023).

**Result:** a practical exact lower-tail certificate, and a worst-case family in which every sampled gene tree can be far from the species tree in NNI distance. The construction can retain the species topology as the unique most probable unrooted gene topology. This is a partial answer: the full distance distribution remains open.

## Main contribution

Put m disjoint balanced four-taxon species clades on a scaffold with one outside outgroup. Early cross-mergers permanently remove one or two of each clade's species cherry splits. Their independent scores Wᵢ satisfy

`d_NNI(G,S) ≥ Σᵢ Wᵢ`.

Each block has an explicit three-outcome law. An exact coefficient recurrence computes its lower tail in **O(mk) rational arithmetic operations and O(k) memory** for radius k. For L loci, the union bound works even when loci are dependent.

With fixed positive child/stem observation lengths, on n=12r+1 taxa,

`P(any of L genes lies within NNI radius 4r of S) ≤ min(1, L βʳ)`,

where β≈0.9515348010<1. Thus a polynomial number of loci need not supply any gene within a radius approximately n/3. Sufficiently long finite ancestral branches also make the matching topology uniquely modal; this failure does not require an anomaly zone.

## Files and exact scope

- [`docs/paper.pdf`](docs/paper.pdf), [`docs/paper.tex`](docs/paper.tex): finite certificate manuscript. Every numbered result has a named Lean counterpart, following the same proof.
- [`EXTENSIONS.md`](EXTENSIONS.md): full hand derivation of the MSC law, actual NNI graph interpretation, all-size construction, and uniquely modal extension.
- [`lean/NNISearch/`](lean/NNISearch/): complete Lean proof drafts for literal marker incompatibility, split-replacement paths, law validity, exact coefficient recurrence, PGF bounds, linear radius, finite event union, and preservation of a mode under small errors.
- [`lean/palomar/NNISearch/`](lean/palomar/NNISearch/): standalone Challenge, Solution, Comparator configuration, and v0.4 provenance metadata.
- [`checks/tail_bound.py`](checks/tail_bound.py): exact practical bound calculator.
- [`checks/verify.py`](checks/verify.py), [`checks/results.json`](checks/results.json): independent exact checks and recorded results.

**Verification status:** Python checks passed; Lean proofs were reviewed as source and by a second agent, but not compiled. No kernel, axiom-audit execution, Comparator run, human review, or Palomar acceptance is claimed. The package is staged for submission and subsequent formal checking. The actual MSC sample paths, graph representation, and coupling in the extension remain hand proofs. Implementation files have no admitted proofs or custom axioms; intentional holes occur only in the independent Challenge.

## Reproduce

From this directory:

```sh
python checks/verify.py
python checks/tail_bound.py --blocks 300 --radius 300 --loci 10000
python lean/scripts/sync_challenge_defs.py --check
```

The calculator example represents 1,201 taxa and returns an upper bound about 5.03187×10⁻³² for any of 10,000 loci being within radius 300. This is a one-sided marker bound, not an exact NNI probability.

Checks cover 25 independent branch-event cases, 168 literal witness checks, 1,068 unrooted trees and 8,256 directed NNI edges through seven taxa, a full five-taxon MSC law, five independent balanced-block mode checks, 2,520 coefficient/PGF comparisons, and 11 linear-radius certificates. `coalescent.py` reuses the exact forest recursion from the earlier MDC package; this directory is standalone.

Optional commands for the next formal review stage (not run):

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
```

Use `palomar/NNISearch/comparator.json` with Palomar's Comparator. The standalone Challenge copies the original definition names, including the inductive path and block structure; the Solution imports the implementation. The synchronization script checks all 20 interfaces. Lean and Mathlib are pinned to v4.37.0-rc1 as in the reference layout.

## Priority and next work

The 2013 problem directly motivates practical search algorithms. The present obstruction shows why an unrestricted guarantee cannot follow merely from observing many gene trees. Useful next targets are positive guarantees under natural branch-length priors, sharper constants, and formal encodings of the process and graph bridges. We parked an attempted comparison through deep-coalescence cost after checking that no universal NNI/deep-coalescence ordering holds.

AI assistance: GPT-6 Astra Pro agents developed, wrote, checked, and packaged this research draft. Publication priority and the uncompiled proof scripts still require specialist/formal review.
