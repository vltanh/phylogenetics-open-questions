# Fixed-reticulation inconsistency of network MDC

**Catalogue questions** `yu2013.5` and `lemay2022.2`. The same counterexample answers the existential inconsistency question for original-arc network MDC.

The certificate proves that network minimum deep coalescence can reject the generating topology even when its true reticulation count is supplied. Both the true network and the rival are actual four-taxon **binary normal level-1 networks with one reticulation**.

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

All 17 theorem targets passed the pinned Lean build and axiom audit. The kernel checked the 30 literal graph costs; three independent exact score calculations agree. Comparator passed with Lean’s default kernel. NanoDa was unavailable locally. The Challenge contains the intentional theorem placeholders.

The formal probability model is the explicitly enumerated finite Kingman transition law. Its standard interpretation as the continuous-time coalescent is stated as model background. The graph score is computed from all directed coalescent histories on the original arcs; unary suppression is not used to alter that objective.

## Reproduce

From this directory:

```sh
python checks/verify.py
python lean/scripts/sync.py --check
python checks/package.py --check
```

With the pinned dependencies available, run `lake build` and `lake env lean scripts/Audit.lean` from `lean/`. Comparator uses `palomar/NetworkMDC/comparator.json`. The local run used a copy of the configuration with NanoDa disabled.

## Scope

The inconsistency result is existential. It concerns exact MDC optimization over candidate classes containing both one-reticulation networks. The prior literature includes empirical failures of the criterion.
