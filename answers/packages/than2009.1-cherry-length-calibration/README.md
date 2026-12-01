# Sharp calibration limits for cherry extra-lineage scores

**Question:** `than2009.1` (Than–Nakhleh, 2009). **Status:** partial, with the finite first-event model verified in Lean.

The paper gives a sharp envelope for the expected reconciled extra-lineage score of a known species cherry with one lineage sampled per species:

\[
\frac23 e^{-t}\leq\mu\leq\left(1-\frac{2}{3(n-1)}\right)e^{-t}.
\]

The finite-$n$ upper factor controls ancestral context without estimating it.
The two endpoint constants come from established monophyly bounds. The paper
derives them by a finite first-event argument and applies them to the reconciled
score. [Mehta, Bryant and Rosenberg (2016)](https://doi.org/10.1073/pnas.1601074113), [Mehta, Steel and Rosenberg (2022)](https://doi.org/10.1089/cmb.2021.0647) Inverting the envelope gives an interval for the coalescent branch length, with maximum untruncated width below `log(3/2)`. An explicit staggered-arrival family proves sharpness in the closure of binary species trees.

The score alone does not identify the branch length: two positive four-species parameter points yield the same Bernoulli mean `13/24`, and hence exactly the same ordered score-string probabilities at every number of independent loci. This does not assert nonidentifiability from all branch scores together.

## Paper and formal scope

- [Draft paper](docs/paper.pdf), [LaTeX](docs/paper.tex).
- [Definitions](lean/CherryCalibration/Defs.lean): concrete finite first-event continuation rules, including the correct pair, cross-pair and outsider-merger rates.
- [Lean proofs](lean/CherryCalibration/Main.lean): local potential identity, operational range, exact inverse calibration, log interval, sharpness formulas, confidence-interval propagation and the collision.
- [Challenge](lean/palomar/CherryCalibration/Challenge.lean) and [Solution](lean/palomar/CherryCalibration/Solution.lean): 21 matching targets.

All numbered results use the explicit first-event representation. The standard MSC probability-space construction, the raw genealogy-to-kernel correspondence and classical Clopper–Pearson coverage are described and credited background outside Lean. They are not additional axioms. The manuscript marks these boundaries explicitly.

All 21 theorem targets passed the pinned build, enforcing axiom audit and
sandboxed Comparator with Lean's default kernel. The audit covered 125 library
and Solution declarations. NanoDa was disabled for the local Comparator run.

## Practical calibration

For a known cherry, count gene trees on which its two taxa fail to form a clade. With independent identically distributed exact gene trees, the following command builds a conservative rational approximation to a 95% Clopper–Pearson interval and transforms it into a coalescent-length interval:

```sh
python3 checks/calibrate.py --taxa 8 --loci 268 --failures 2
```

The counts are illustrative of the motivating paper's example; this command does not reanalyze its raw biological data. Alternatively supply any valid interval for the population mean:

```sh
python3 checks/calibrate.py --taxa 8 --lower 1/100 --upper 1/25
```

An upper endpoint `null` means positive infinity. A zero observed count does not justify declaring an infinite true branch; the sampling interval is retained. Confidence coverage depends on the supplied interval and model assumptions, not merely on the algebraic transformation.

## Checks and submission

```sh
python3 checks/verify.py
python3 checks/msc_verify.py
python3 lean/scripts/sync_challenge_defs.py --check
```

The exact checks passed 100 independent root recursions, 84,375 first-event kernels, 21,000 staggered inversions, 2,047 ordered collision strings and 336 binomial coverage laws. These are independent implementation checks, not replacements for proofs.

Read [SUBMISSION.md](SUBMISSION.md) for the pinned project and Palomar commands, and [RESEARCH.md](RESEARCH.md) for source screening, prior art and the next concrete targets. The package follows `fischer2025-perfect.3-fixing-taxon-extremum`.

## Credits and license

The-Anh Vu-Le directed the question selection and requested the research package. OpenAI Codex generated the arguments, source drafts, implementation and manuscript; an independent coordinating agent reviewed the mathematics and sources. No human expert endorsement is claimed. Apache-2.0, as in the repository.
