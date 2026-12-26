# Exact conditional HD-motif tests

**Partial answer to `szabo2016.1`.** This directory gives an automatic conditional
HD-prevalence test, an exact counting algorithm, and a sparse counting-hardness
result.

Szabó's [2016 thesis](https://doi.org/10.15476/elte.2016.008), §§5.4–5.6, asks
whether an unusually high fraction of HD-bearing proteins in a selected subtree
can be detected automatically. Here an HD dyad is detected **after removing gaps
within each protein row**. The null randomizes alignment columns jointly across
all taxa, preserving their dependence. Optional fixed strata restrict which
columns can exchange places. Known ancestral residues and process classes are
one justified source of strata.

## Results

| Result | Precise scope |
| --- | --- |
| Exact conditional test | Under invariance of the joint column law under the permitted shared permutations. Includes finite-sample validity of the fixed-replicate plus-one Monte Carlo test, with ties included. |
| Entire clade scan | The maximum over a supplied fixed or permutation-invariant family is recalculated on every shuffle. This tests the global invariant null. It does not claim strong familywise control for mixed null/non-null clades. |
| Exact multiplicity algorithm | A gap-aware three-state automaton per taxon and multiplicity-weighted transitions count **labelled** orders, including duplicate columns. At most `3^r × ∏(m_j + 1)` states and `d` outgoing transitions per state. |
| Polynomial for fixed taxa/class counts | Polynomial in alignment length when the numbers of taxa and fixed site classes are fixed. The exponent depends on these parameters. This is not an FPT bound or a practical scalability claim. |
| Sparse hardness | Counting permutations at or above an **input threshold** is #P-complete, and threshold attainment is NP-complete, already over ordinary amino acids H/D/A, with exactly one H and D per row and three non-A entries per column. |

The hardness construction uses one column per vertex and one row per arc of a
directed graph. The arc row has H at its tail and D at its head. It contains HD
exactly when that arc is consecutive in the column order. Thus the number of
orders scoring `n − 1` is exactly the number of directed Hamiltonian paths.
The sparse source class and its established #P-completeness are credited to
[Bosboom et al. (2020), Theorem 3.2](https://doi.org/10.2197/ipsjjip.28.987).

**The hardness statement is about a supplied threshold.** It does not establish
hardness of the particular p-value whose threshold must be the score of the
displayed input order. The algorithm computes either kind of tail and reports
whether the requested threshold is the observed one.

## What is and is not settled

Joint column shuffling and permutation-rank validity are established ideas;
they are credited in [LITERATURE.md](LITERATURE.md). The proposed new contribution
is the HD-specific exact counting formulation, literal sparse reduction, and
grouped algorithm with an explicit statistical interface.

This is a **conditional** answer, not a complete neutral-evolution test for
arbitrarily inferred alignments. A fixed ancestral word alone does not justify
unrestricted column shuffling. When the ancestor and site classes are known,
stratification by those fixed values handles independent-site models without
fitting their nuisance transition probabilities. Unknown/inferred ancestors,
dependent indels, estimated-alignment effects, biological power, and full
pipeline validation remain open. Rejection does not identify motif-specific
selection uniquely.

## Run the reference implementation

```sh
python3 solver/hd_permutation.py solver/example.json
python3 solver/hd_permutation.py solver/stratified_example.json
python3 checks/verify.py
python3 checks/static_audit.py
```

The examples yield exact tails `276/720 = 23/60` for a centered clade scan and
`20/48 = 5/12` for a stratified scan. See [solver/README.md](solver/README.md) for
the input format, optional known root, exact state budget, and fixed-replicate
Monte Carlo mode. These are synthetic demonstrations.

## Paper, Lean, and submission

- [Draft paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Lean library](lean/HDPermutation/Main.lean), [independent Challenge](lean/palomar/HDPermutation/Challenge.lean), and [matching Solution](lean/palomar/HDPermutation/Solution.lean).
- [Theorem correspondence](THEOREM_MAP.md), [verification record](VERIFICATION.md), and [review notes](REVIEW.md).
- [Submission instructions](SUBMISSION.md), Comparator configuration, official v0.4 metadata, pinned dependencies, and a deterministic archive.
- [Source question and scope](RESEARCH_SELECTION.md).

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The finite rank bounds require invariant laws. The graph encoding concerns the maximum score threshold. Model adequacy, the complexity of the source problem and the cost of the implementation are outside the formal results.
