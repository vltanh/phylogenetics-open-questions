# Minimum spread: literature resolution and an explicit shallow reduction

**Status: Claimed (answered in the literature; explicit reduction draft).**

Question `asano2012.6` asks for the complexity of computing the minimum spread
of a phylogenetic network. **General NP-hardness was already reported by Jesper
Jansson on October 11, 2012**, crediting independent observations of Sylvain
Guillemot and Philippe Gambette and the 1995 theorem of Goldberg, Golumbic,
Kaplan and Shamir. This package records that resolution; it does not claim a
new discovery of general hardness.

The [paper](docs/paper.pdf) and [Lean proofs](lean/MinimumSpread/Main.lean) give
an explicit matrix-to-network reduction that preserves every taxon order and
every positive threshold. Its networks are simple, temporal, stack-free and of
height three; every reticulation has exactly one child, a labelled leaf.
Tree outdegrees and reticulation indegrees are unrestricted.

The standard complexity consequences are:

- For every fixed `k >= 2`, deciding minimum spread at most `k` is NP-complete
  even for that shallow network class.
- A polynomial-time approximation factor strictly below `3/2`, or an FPT
  algorithm parameterized only by the spread threshold, would imply `P = NP`.
- Threshold one is ordinary consecutive-ones recognition after cluster
  extraction, so it is polynomial-time solvable.

The fixed-level, binary, bounded-indegree and tree-child restrictions remain
outside this result. The particular restricted realization is spelled out here;
its publication priority has not been independently established.

## What is included

| Component | Location |
| --- | --- |
| Paper and source | `docs/paper.pdf`, `docs/paper.tex` |
| Literal DAG/path proof library | `lean/MinimumSpread/` |
| Independent 38-target Challenge and Solution | `lean/palomar/MinimumSpread/` |
| Exact solver and optional compact MILP | `src/minimum_spread.py` |
| Finite independent checks | `checks/verify.py` |
| Literature, exclusions and scope | `RESEARCH.md`, `STATUS.md`, `PROOF_MAP.md` |
| Verification and external submission instructions | `VERIFICATION.md`, `SUBMISSION.md` |
| Deterministic Palomar-ready source bundle | `submission.zip`, `MANIFEST.sha256`, `submission.sha256` |

## Run the solver

```sh
python src/minimum_spread.py examples/four_taxa.json
python src/minimum_spread.py examples/four_taxa.json --network
python src/minimum_spread.py examples/four_taxa.json --method hybrid
```

The default exact solver uses only Python's standard library. `hybrid` uses an
optional SciPy/HiGHS integer-program solution as an upper bound, then completes
the exact search. `--method milp` returns a feasible upper bound with an exact
order check; numerical solver optimality is not presented as a rigorous
certificate. The worst-case exact search is exponential.

The four-taxon example has optimum two: it asks all six taxon pairs to be
intervals, while a linear order has only three adjacent pairs.

## Verification boundary

The pinned Lean build passes. All 38 Solution targets and 467 declarations
in the library and Solution passed the local axiom audit. Comparator and
NanoDa validation are pending.

The substantive formal core includes run arithmetic, normalization, actual
directed-path semantics, degree witnesses, temporal/stack-free structure,
depth bounds and the order-preserving decision reduction. Published
consecutive-ones NP-completeness and PQ-tree recognition are cited background;
complexity-class machinery and Python-to-Lean refinement are not claimed as
formal targets. See [the exact map](PROOF_MAP.md).

Independent checks passed for 372 literal networks, 77,120 complete order
comparisons, 365,920 run/adjacency identities, 372 exact-solver comparisons and
13 MILP candidates. All 38 statements and copied definitions synchronize
exactly; no proof-library or Solution admissions/custom axioms occur.

## Primary sources

- [Asano et al., 2012](https://doi.org/10.1016/j.ins.2012.01.038), the original
  definition and question.
- [Jansson, October 11, 2012](https://phylonetworks.blogspot.com/2012/10/an-open-question-about-computational.html),
  explicit prior resolution and credit to Guillemot and Gambette.
- [Goldberg et al., 1995](https://doi.org/10.1089/cmb.1995.2.139), fixed-`k`
  consecutive-ones NP-completeness for every `k >= 2`.
- [Booth and Lueker, 1976](https://doi.org/10.1016/S0022-0000(76)80045-1),
  polynomial recognition at threshold one.

## Credits and license

The-Anh Vu-Le directed the research. OpenAI ChatGPT agents audited the sources,
developed the explicit reduction and implementation, and wrote this manuscript
and the Lean formalization. No person is claimed to have checked the work.
Apache-2.0; see [LICENSE](LICENSE).
