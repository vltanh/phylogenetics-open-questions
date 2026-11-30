# Fixed-reticulation inconsistency of network MDC

**Question:** `yu2013.5` (2013), also advancing the duplicate consistency question `lemay2022.2`.

The draft proves that network minimum deep coalescence can reject the generating topology even when its true reticulation count is supplied. Both the true network and the rival are actual four-taxon **binary normal level-1 networks with one reticulation**.

For cherry-population survival `x`, ancestral-population survival `y`, and inheritance probability `gamma`, the expected advantage of the rival is

```
gamma*(1-x)*(1-y) + x*y^3/3 - x*y/2 + 2*x/3 + y - 1.
```

For `3/4 ≤ x,y ≤ 1` and every `0 ≤ gamma ≤ 1`, this is at least `(19+16*gamma)/256`. The interior gives positive finite lengths and nondegenerate inheritance. At `x=y=9/10`, `gamma=1/2`, the gap is exactly **3187/10000**. With `m` independent loci, the probability that the true network even ties this rival is at most **(9021/10000)^m**. Penalties depending only on taxon and reticulation counts cancel.

The 2013 authors already observed empirical inconsistency. This contribution supplies an explicit analytic certificate, a parameter region and an exponential finite-sample bound; it does not claim the first empirical observation.

## Files

- [Manuscript](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Literal networks and complete history enumeration](lean/NetworkMDC/Networks.lean).
- [Finite Kingman history law](lean/NetworkMDC/Probabilities.lean), [risk and finite-product proofs](lean/NetworkMDC/Risk.lean), and [graph/probability integration](lean/NetworkMDC/Main.lean).
- [Independent Challenge](lean/palomar/NetworkMDC/Challenge.lean), [Solution](lean/palomar/NetworkMDC/Solution.lean), [Comparator configuration](lean/palomar/NetworkMDC/comparator.json), and [Palomar metadata](lean/palomar/NetworkMDC/formalization.yaml).
- [Submission archive](submission.zip), [source and selection audit](SOURCES.md), [verification record](VERIFICATION.md), and [theorem map](THEOREMS.md).

## Verification status

**Source-reviewed Lean draft; uncompiled.** Mathematical review, three independent exact score calculations, polynomial/probability checks, source-level theorem alignment and PDF inspection are performed. No Lean build, kernel axiom audit, Comparator, NanoDa or external Palomar submission is claimed. The only intentional proof placeholders are the Challenge targets. Proof libraries and Solution contain no `sorry`, added axioms or native-evaluation proof shortcuts.

The formal probability model is the explicitly enumerated finite Kingman transition law. Its standard interpretation as the continuous-time coalescent is stated as model background. The graph score is computed from all directed coalescent histories on the original arcs; unary suppression is not used to alter that objective.

## Reproduce

From this directory:

```sh
python checks/verify.py
python lean/scripts/sync.py --check
python checks/package.py --check
```

To perform the compilation and proof replay omitted in this session, install the pinned Lean toolchain, then from `lean/` run `lake build`, `lake env lean scripts/Audit.lean`, and run the standard Palomar Comparator against `palomar/NetworkMDC/comparator.json` in its supported sandbox. The package requests only `propext`, `Quot.sound`, and `Classical.choice` as permitted axioms; that allowlist has not been executed here.

## Scope

This is a draft resolution of the existential inconsistency question. It does not classify all generating networks or global minimizers, establish the smallest possible number of taxa, estimate inheritance probabilities consistently, or provide a replacement estimator. One question directory and one PR are used. Specialist novelty review and Lean elaboration remain pending.
