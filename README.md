# The sharp ASTRAL ratio for the original input-split restriction

**Question:** `lafond2019.2`, Lafond–Scornavacca, *On the Weighted Quartet Consensus Problem* (2019; conference version 2017). Is the factor-two guarantee tight when ASTRAL may combine splits from all input trees?

The draft answers this question for its original search space. For every fixed number `k ≥ 2` of input trees,

\[
\sup \frac{\mathrm{OPT}_{\Sigma}}{\mathrm{OPT}}=2-\frac{2}{k},
\]

where the supremum ranges over finite binary-tree profiles with positive optimum, and `Σ` is exactly the union of input splits. Thus no universal factor below two is possible. The standard metric medoid bound gives the upper bound; the new contribution is an explicit family proving sharpness even after every eligible split recombination is allowed.

## Explicit family and stronger conclusions

Use `k` movable taxa, `H` stationary taxa, and two outside blocks of `M` taxa. Each input moves one different movable taxon from the first caterpillar to the stem of one outside block. The draft determines both optimum costs:

\[
I=k(k+H-1)M^2+2MH\binom{k}{2}+4M\binom{k}{3}
 +H\binom{k}{3}+2\binom{k}{4},
\]

\[
J=\bigl[H(k-2)+(k-1)(k-3)\bigr]M^2,
\qquad \mathrm{OPT}=I,\quad\mathrm{OPT}_{\Sigma}=I+J.
\]

For `k ≥ 4`, the central tree and the first relocated input are the unique respective optimum topologies. For fixed `k ≥ 3`, setting `H=M=t` gives a ratio tending to `2−2/k`. The sharper finite bound is

\[
0<2-\frac2k-\frac{I+J}{I}
 <\frac{(k-1)^2}{kt}<\frac{k}{t}\quad(t\ge1).
\]

Taking `t=k²` gives `k+3k²` taxa and a ratio greater than `2−3/k`.

The proof uses a single missing central split. Binary hierarchy maximality forces every feasible candidate to contain an incompatible split, and the input split union allows only the `k` relocation splits. Each forces an exactly counted set of minority quartets. This controls the whole restricted search space, rather than comparing only the input trees.

## Files

- [Draft paper](docs/paper.tex) and [rendered PDF](docs/paper.pdf).
- [Main Lean statements](lean/AstralRatio/Main.lean) and [paper–Lean correspondence](docs/proof-map.md).
- [Independent Challenge](lean/palomar/AstralRatio/Challenge.lean), [Solution](lean/palomar/AstralRatio/Solution.lean), [Comparator configuration](lean/palomar/AstralRatio/comparator.json), and [metadata](lean/formalization.yaml).
- [Exact graph and dynamic-programming checks](checks/verify.py) and [independent four-taxon diagram checks](checks/verify_smallcharts.py).
- [Verification record](VERIFICATION.md), [research record](RESEARCH.md), [sources](SOURCES.md), and [submission instructions](PALOMAR.md).

## Scope and verification level

The theorem concerns optimization over the **original union of input splits**. An implementation that adds other splits has a different feasible set and may escape this obstruction. No lower bound for every later ASTRAL heuristic is claimed.

Lean represents a binary unrooted tree by rooting at one fixed leaf and recording the remaining binary hierarchy. The constructed trees, quartet restrictions, missing split, forced quartet discrepancies, and cost counts are explicit. Quartet supports use canonical disjoint block coordinates. They are not supplied as unproved profile or incidence assumptions.

The mathematical arguments and Lean proof source have been reviewed across the parallel agents. Executed verification uses exact integer/rational computations and static source checks. **Lean elaboration, compilation, kernel replay, Comparator, and NanoDa have not been run.** The proof library and Solution contain no intentional proof holes; only the independent Challenge has its required target holes. See `VERIFICATION.md` for the precise checks and formal statement mapping.

The layout and pinned environment follow `fischer2025-perfect.3-fixing-taxon-extremum`. Reproduce the executed checks from this directory:

```sh
python checks/verify.py
python checks/verify_smallcharts.py
python lean/scripts/sync_challenge_defs.py --check
python checks/source_audit.py
python checks/check_submission.py
python checks/package_submission.py --check
```

The first four checks require Python's standard library; metadata validation also uses PyYAML and jsonschema. These commands do not compile Lean or submit anything to Palomar.
