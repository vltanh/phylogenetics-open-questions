# Merger-history certificates for linear clade invariants

**Question:** `allman2011-clades.6` (2011), “Other summary methods.”  
**Status:** constructive partial result; source-reviewed, **uncompiled** Lean drafts.

[Paper](docs/paper.pdf) · [LaTeX](docs/paper.tex) · [Source and scope](docs/RESEARCH.md) · [Submission instructions](SUBMISSION.md)

Allman, Degnan and Rhodes asked for general constructions explaining additional linear clade invariants beyond their Theorem 6. This package separates uniform pair-merger choices from coalescent waiting times, provides exact certificates for all six existing four/five-taxon extra relations, and gives a closed invariant family for arbitrarily large sibling-cherry root fans.

## Results

1. **Concrete count-history separation.** The standard Kingman count polynomials have distinct lowest exponents and nonzero pivots. An adaptive postorder protocol is zero throughout the physical open survival-parameter cube exactly when every conditional leaf score is zero. The proof fixes earlier counts before eliminating later parameters.
2. **All six source relations.** Literal rooted-tree mergers and actual clade indicators give conditional score zero in all **45 feasible count strata** (55 relation–stratum checks). Thus all six hold under arbitrary mixtures of those same histories. The equations themselves are ADR's published results; their discovery is not claimed here.
3. **An unbounded structural family.** Let `ab` and `de` be sibling cherries with a common stem, and let `m ≥ 1` singleton outgroups join them at the root. For any selected outgroup `c`,

   `(2m−1)[p(AB)−p(DE)−2p(ABD)+2p(ADE)] − 3m(m+1)[p(ABC)−p(CDE)] = 0`.

   A first-merger table derives the formula. It specializes to the published pseudocaterpillar relation at `m=1`; the zero-outgroup case gives the balanced quartet relation. For `m>1`, the species root is **multifurcating**. The three-contrast projection has exactly one linear relation, and identifies the signed cherry-entry asymmetry `Δ` and its product with the three-lineage stem survival probability `θ`; it identifies `θ` when `Δ ≠ 0`.

This does not supply a closed combinatorial basis for arbitrary binary species trees. Finite nullspace/score certificates are distinguished from the direct structural construction.

## Exact formal boundary

The 30 Challenge/Solution targets use the same definitions and statements as the paper.

- **Literal small-tree semantics:** `Tree`, its descendant-label clades, uniform unordered pair mergers, complete ranked-history lists, integer scores, and actual clade frequencies. `score_frequency_bridge` connects the score to the displayed frequency functional.
- **Arbitrary size:** concrete pure-death polynomials and an adaptive finite protocol. The general compiler from an arbitrary raw species-tree datatype to this protocol is not formalized.
- **Fan:** first-step designated-pair/triple root recurrences, a seven-row table of primitive clade channels, stem/entrance conditioning, closed formulas and all projection/recovery conclusions. The general raw-forest-to-table interpretation is a reviewed combinatorial argument, not a Lean theorem.
- The continuous-time MSC construction and disintegration into count histories are cited background. No conclusion is hidden in an axiom or in a hypothesis saying the target invariant holds.

## Verification

Exact checks passed:

| Check | Count |
| --- | ---: |
| Distinct feasible edge-count strata | 45 |
| Relation–stratum zero scores | 55 |
| Literal small-tree ranked histories | 1,277 |
| Tree/partition clade-marginal comparisons | 990 |
| Literal root ranked histories | 59,598 |
| Pair/triple root recursion identities | 200 |
| Exact fan parameter cases | 640 |
| Count polynomials: pivots, normalization, forward equations | 66 |

The tree and partition implementations are separate. These checks validate mathematics and representations; they are not a machine proof of the general statements. The finite Lean certificates use plain `decide`, with no `native_decide`/`ofReduceBool` trust extension.

**Lean compilation, kernel replay, executed axiom inspection, Comparator, NanoDa, and external Palomar submission have not run.** The complete proof-term drafts were inspected by research agents. No human expert endorsement is claimed.

```sh
python checks/verify.py
python lean/scripts/sync_challenge_defs.py --check
python checks/audit_sources.py
```

Install the checked Python dependencies with `python -m pip install -r checks/requirements.txt`. To repeat official metadata validation, pass `--schema /path/to/v0.4.schema.json` to `checks/audit_sources.py`.

The source package includes `submission.zip`, its SHA-256 checksum and a file manifest. Rebuild with `python checks/build_submission.py`, or verify exact contents with `python checks/build_submission.py --check`.

For subsequent formal validation:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/CladeHistories/comparator.json
```

Lean/Mathlib are pinned at `v4.37.0-rc1`, with dependency commits in `lean/lake-manifest.json`.

## Layout

- `docs/`: paper, source question, research/scope and verification notes.
- `lean/CladeHistories/`: canonical definitions and the Small, Kernel, Fan, Main modules.
- `lean/palomar/CladeHistories/`: independent Challenge, Solution, comparator configuration and v0.4 metadata.
- `lean/scripts/`: exact definition/header synchronizer and future axiom audit.
- `checks/`: independent exact implementations and results.

## Sources and credit

The primary source is [Allman–Degnan–Rhodes (2011)](https://doi.org/10.1016/j.jtbi.2011.08.006), especially Theorem 6 and Appendix B. Count-transition probabilities are established work of [Tavaré (1984)](https://doi.org/10.1016/0040-5809(84)90027-3); ranked histories and root monophyly probabilities are credited to [Rosenberg (2003)](https://doi.org/10.1111/j.0014-3820.2003.tb00355.x).

The-Anh Vu-Le directed the project. OpenAI Codex research agents developed the arguments, wrote the manuscript/code and independently reviewed the mathematics and formal boundaries. This directory follows the requested `fischer2025-perfect.3-fixing-taxon-extremum` layout. Apache-2.0, under the repository license.
