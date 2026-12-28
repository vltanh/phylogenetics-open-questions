# All maximum-likelihood edge parameters for one multistate character

**Question:** [`tuffley1997.1`](https://github.com/vltanh/phylogenetics-open-questions/blob/f1b72f26a0a0763302ac7caf90e0f060fc6fd719/questions.tsv), Tuffley and Steel (1997), Section 7.
Classify every edge-parameter vector maximizing the probability of one character
under the fully symmetric model, for every number of states, including continua
of solutions.

## Result

Let `q_e = r p_e` be the reset probability of an edge. Delete a set `C` of edges.
Call `C` valid when every resulting component contains observed vertices of at
most one state. Let `k(C)` count only components that contain an observation,
and let `M` be the minimum of `k(C)` over valid cuts.

Define `S = {e : q_e = 1}` and `D = {e : q_e > 0}`. Then

> **The vector maximizes likelihood exactly when `S` is valid and `k(D) = M`.**

The maximum is `r^(-M)`. For a phylogenetic tree whose nonempty leaf set is observed,
the established parsimony correspondence gives `M = parsimony + 1`.
Two component computations therefore classify a candidate after one parsimony
calculation. The values strictly between zero and one are arbitrary: changing
them while preserving zero and saturated edges preserves optimality.

This includes arbitrarily many taxa, arbitrary tree shapes, and every `r >= 2`.
The proved graph theorem is stronger: it allows any graph with finitely many
edge labels and any finite observed-vertex set. On a graph with cycles, the
model is explicitly independent edge deletion followed by uniform component
colouring. No biological network interpretation is asserted.

## What the paper and Lean prove

The [draft paper](docs/paper.pdf) and [source](docs/paper.tex) use the same
random-cluster likelihood as the Lean code. Every numbered result is formalized:

| Paper | Lean declaration |
| --- | --- |
| Theorem 2.1: maximum value and endpoint attainment | `likelihood_le`, `maximum_endpoint_attained` |
| Theorem 2.2: complete classification | `likelihood_eq_iff`, `maximizes_iff` |
| Corollary 2.3: arbitrary `r >= 2` | `symmetric_maximizers` |
| Lemma 3.1: graph monotonicity | `valid_mono`, `componentCount_mono` |
| Lemma 3.2: Bernoulli weights and support | `weight_nonneg`, `weight_sum`, `weight_pos_iff` |
| Lemma 3.3: equality in a weighted average | `weighted_average_le`, `weighted_average_eq_iff` |
| Proposition 4.1: fractional support invariance | `same_support_same_optimality` |

Connected components, validity, and the minimum are defined from an actual
labelled graph. Their properties are proved, not supplied as hypotheses.
Components containing no observations contribute probability one after their
unobserved state is summed out; counting every component would be incorrect.

**Explicit boundary:** the established equivalence between the tree Markov model
and this random-cluster model is cited from Casanellas and Steel (2017),
Proposition 5. The established identity `M = parsimony + 1`, the standard
parsimony dynamic program, and its runtime are background facts, outside this
formalization. The new classification itself is proved for the explicitly
defined graph model. This is a result for one character on a fixed tree, or
per character under no common mechanism. It is not an algorithm for optimizing
an alignment with shared branch lengths.

## Verification

Lean and Mathlib are pinned to `v4.37.0-rc1`.

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge.py --check
lake env lake comparator --config=palomar/LikelihoodFaces/comparator.json
cd ..
python3 checks/classify.py --verify
```

After installing the dependencies, `python3 scripts/verify.py` in `lean`
provides a sequential compilation route using `lean -j1 -DautoImplicit=false`,
followed by the axiom audit and statement-synchronization check.

For comparison of the compiled modules, `python3 scripts/compare_exports.py`
uses the bundled `leanexport` and Comparator's documented export-input mode.
It retains Comparator's sandbox and runs the configured independent kernel.
Temporary exports contain the selected declarations and the builtin targets
required by Comparator; the result is saved to `.lake/comparator-report.json`.
This mode certifies the exported statements and proofs. Compilation from the
project sources and statement synchronization are the preceding verification
steps; this is not a fresh source build inside Comparator's sandbox.
The option `--per-theorem` lowers peak memory by comparing each configured
theorem separately with the same permitted axioms and builtin targets.

The Challenge intentionally contains the five theorem holes expected by
Palomar. It imports only Mathlib and carries independent copies of the
definitions. The Solution imports the proved library, does not import the
Challenge, and contains no proof holes. The synchronization script generates
identical theorem statements in both files and checks the copied definitions.

**Validation record (2026-11-29):** all six library modules and both Palomar
modules compiled successfully with the pinned toolchain, using direct
`lean -j1 -DautoImplicit=false` invocations in dependency order. The axiom audit
passed for all 14 listed declarations: the only dependencies are `propext`,
`Classical.choice`, and `Quot.sound`. There is no `sorryAx` or custom axiom in
the proved results. The definition and theorem synchronization check passed.
The exact Python regression checks passed all 136 specified parameter cases,
independently comparing the random-cluster sum and the Markov state-assignment
sum. In Comparator's documented export mode, all five statement comparisons
and all five axiom checks succeeded. The sandbox remained enabled.
Comparator's Lean and NanoDa rechecks could not start because the platform
denied Bubblewrap's `NETLINK_ROUTE` socket. Full Comparator acceptance therefore
remains platform-blocked; its kernel subprocesses never started. The preceding
direct Lean kernel verification is complete.
The [verification record](checks/verification.md) and
[machine-readable Comparator report](checks/comparator-report.json) preserve
the commands, all five comparison outcomes, and the exact platform error.

## Reference implementation

```sh
python3 checks/classify.py                 # three-state fractional optimum
python3 checks/classify.py instance.json   # exact rational input
```

Input:

```json
{
  "r": 3,
  "vertices": [0, 1, 2, 3],
  "edges": [[0, 1], [0, 2], [0, 3]],
  "states": {"1": 0, "2": 1, "3": 2},
  "q": ["1", "1", "1/2"]
}
```

The documented application is a phylogenetic tree with its leaves observed.
Additional partial, internal, and empty-observation cases appear in the exact
regression checks; those checks are outside the cited tree application.
The output reports whether the vector is optimal, the parsimony score, the
maximum likelihood, and both separate checks. Vertex labels in this CLI are
integers. The Python program is an implementation of the proved criterion;
its interpreter execution is not itself formalized.

## Literature and remaining scope

- Tuffley and Steel, [1997](https://doi.org/10.1007/BF02459467): original
  likelihood value and optimizer question.
- Steel and Penny, [2000](https://doi.org/10.1093/oxfordjournals.molbev.a026364):
  distinct likelihood objectives and the no-common-mechanism interpretation.
- Fischer and Thatte, [2010](https://doi.org/10.1007/s11538-009-9446-2):
  restricting edge probabilities or imposing a molecular clock can change
  the parsimony/likelihood correspondence.
- Fischer, [PhD thesis, Section 5.1](https://ir.canterbury.ac.nz/server/api/core/bitstreams/09622962-7308-415a-a5f8-dd54b2a84748/content):
  full endpoint proof, explicitly distinguishing observed and unobserved
  components.
- Casanellas and Steel, [2017](https://doi.org/10.1007/s00285-016-1055-8):
  equal-input/random-cluster equivalence, Proposition 5.
- Sankoff, [1975](https://doi.org/10.1137/0128004): the parsimony dynamic program.

The literature search found the known likelihood value and random-cluster
representation, but did not locate this two-cut classification. Historical
priority remains subject to specialist review. The original paper's full text
was unavailable through the retrieval route in this run; the question's
Section 7 provenance is taken from the repository catalogue, and the model and
endpoint formula were checked against the accessible primary follow-up works.

The classification leaves no state-count or tree-size subcase open in its
stated model. Extending it to nonuniform stationary frequencies, coupled
parameters across sites, or molecular-clock constraints is additional work,
not a claim of this package.

## Palomar and layout

The submission project path is
`tuffley1997.1-likelihood-maximizers/lean`. The files in
[`lean/palomar/LikelihoodFaces`](lean/palomar/LikelihoodFaces) include the
independent Challenge, Solution, comparator configuration, and registry metadata.
No external submission has been made.

- `lean/LikelihoodFaces/Defs.lean`: model and exact likelihood.
- `lean/LikelihoodFaces/Components.lean`: graph monotonicity and minimum.
- `lean/LikelihoodFaces/Weights.lean`: weights and supported cuts.
- `lean/LikelihoodFaces/Average.lean`: equality in a finite weighted average.
- `lean/LikelihoodFaces/Main.lean`: coefficient bound and attainment.
- `lean/LikelihoodFaces/Classification.lean`: complete optimizer theorem.
- `lean/scripts/`: axiom audit and statement synchronization.
- `docs/paper.tex`, `docs/paper.pdf`: the draft paper.
- `checks/classify.py`: exact reference implementation and regression checks.

The-Anh Vu-Le directed the project. OpenAI Codex developed the argument,
formalization, manuscript, and implementation; a coordinating agent supplied
the weighted-average lemma and reviewed the proof boundary. No human review
is asserted. License: Apache-2.0, as in the repository.
