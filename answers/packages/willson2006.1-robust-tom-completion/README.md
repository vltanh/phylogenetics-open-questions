# Robust TOM reconstruction by pair completion

**Question:** [`willson2006.1`](https://doi.org/10.1007/s11538-005-9044-x), theoretical robustness of reconstruction of tree-like originating-weight metric networks from perturbed distances.

This package proves a uniform reconstruction guarantee for every finite TOM network in Willson's source model. The observed base must include the root, every leaf, and every vertex with one child. The topology is unknown; zero originating weights at hybrid vertices are allowed.

If every positive originating weight is at least `λ > 0`, and every observed distance has error at most `ε ≥ 0`, then **`6 ε < λ` guarantees exact recovery of every vertex, observation label, ancestor relation, and arc**. Originating weights are recovered within `3 ε` at one-parent vertices and `6 ε` at two-parent vertices. Clipping negative estimates at zero preserves those bounds and the source positivity conditions.

## Construction

For observations `a,b` and observed root `r`, compute

\[
\widehat G_{ab}=(\widehat d_{ra}+\widehat d_{rb}-\widehat d_{ab})/2.
\]

Every latent vertex is the most recent common ancestor of two observations, allowing a repeated observation. Thus the `m²` ordered pairs cover every vertex. For pairs `P=(a,b)` and `Q=(c,d)`, take the minimum `M` of the six kernel entries on `ab, ac, ad, bc, bd, cd`. Set

\[
E(P,Q)=\widehat G_{ab}+\widehat G_{cd}-2M,
\qquad S(P,Q)=2(\widehat G_{ab}-M).
\]

The pairs represent the same vertex exactly when both

\[
|\widehat G_{ab}-\widehat G_{cd}|\le3\varepsilon,
\qquad E(P,Q)\le6\varepsilon.
\]

The vertex represented by `P` is an ancestor of the vertex represented by `Q` exactly when `S(P,Q) ≤ 6 ε`. Covers of this recovered order are the arcs. Pair coverage, the six-min identity, and strict depth separation are proved from the original source assumptions; none is assumed as a reconstruction oracle.

The proof handles a zero-weight hybrid by finding a positive-weight parent outside any strict ancestor's downset. This is why zero hybrid weights do not cause vertex merging under the stated source conditions.

## Contents

| Path | Content |
| --- | --- |
| [`docs/paper.tex`](docs/paper.tex), [`docs/paper.pdf`](docs/paper.pdf) | Draft paper and rendered PDF; seven numbered mathematical results |
| [`lean/TomCompletion`](lean/TomCompletion) | Definitions, finite coverage, stability, exact classification, source bridge, weight bounds |
| [`lean/palomar/TomCompletion`](lean/palomar/TomCompletion) | Independent Challenge, proved Solution, comparator config, `formalization.yaml` v0.4 |
| [`lean/scripts/Audit.lean`](lean/scripts/Audit.lean) | Axiom audit for every library theorem and every submitted Solution theorem |
| [`algorithm/reconstruct.py`](algorithm/reconstruct.py) | Reusable exact-rational reconstruction program, `O(m⁴)` arithmetic operations |
| [`checks/verify.py`](checks/verify.py) | Independent source-graph checks of topology, labels, order, and weights |

## Reproduce

Lean and Mathlib are pinned to `v4.37.0-rc1`. From this directory:

```sh
python checks/verify.py
cd lean
lake exe cache get
lake build
python scripts/sync_challenge_defs.py --check
lake env lean scripts/Audit.lean
```

The Challenge imports only `TomCompletion.Defs`, which contains no project theorem, axiom, or proof hole. The Solution imports the proof library and never imports the Challenge. The synchronization check verifies the proof-independent import closure, the verbatim theorem headers, and the comparator declaration list. Only deliberate Challenge placeholders use `sorry`; the proof library and Solution have none.

The independent checks build ancestor sets from directed graph inputs, calculate the source symmetric-difference distance directly, and perturb it using exact rational numbers. **52 source graphs and 468 noise trials pass**, including products of chains, serial diamonds, trees, zero-weight hybrids, and noise as large as `0.999 λ/6`. These are implementation checks; the Lean theorem holds for arbitrary finite sizes. See the [verification record](docs/verification.md) and [axiom audit](docs/axiom-audit.txt).

To reconstruct supplied data:

```sh
python algorithm/reconstruct.py --input distances.json
```

The JSON fields are `labels`, `root` (an observed label), `epsilon` (a rational string), and a square `distances` array of rational strings. For example:

```json
{
  "labels": ["r", "a", "b"],
  "root": "r",
  "epsilon": "0",
  "distances": [["0", "1", "2"], ["1", "0", "3"], ["2", "3", "0"]]
}
```

The output gives vertex representatives, edges, originating weights, and the placement of every observed label. The algorithm needs the supplied error bound but does not need `λ`. Its correctness is conditional on the source model and separation promise; it is not a nearest-network fitting procedure for arbitrary data. The Python implementation is experimentally checked, not extracted from Lean. Rational bit complexity is additional to the stated arithmetic-operation bound.

## Paper–Lean correspondence

| Paper result | Main Lean declarations (`TomCompletion`) |
| --- | --- |
| Lemma 1: pair coverage | `pair_coverage` |
| Lemma 2: source distance and depth gap | `originDistance_eq`, `depth_bot`, `positive_witness`, `depth_rankGap` |
| Proposition 3: completion and errors | `common_exact`, `common_close`, `completedDistance_close`, `ancestralSlack_close`, `overlap_exact`, `overlap_close` |
| Theorem 4: exact kernel classification | `kernel_reconstruction` |
| Theorem 5: source reconstruction and labels | `tom_reconstruction`, `observed_labels` |
| Theorem 6: weights | `one_parent_origin`, `two_parent_origin`, `representative_height_error`, `tom_one_parent_weight_error`, `tom_two_parent_weight_error`, `recovered_positive` |
| Lemma 7: efficient parent scans | `estimated_height_strictMono`, `maximal_height_parent`, `second_parent_selection` |

Every numbered mathematical statement is formally proved with the paper's argument. The operation count, executable implementation, literature interpretation, and the equivalence between the source directed-graph presentation and its finite ancestry order are explained separately rather than presented as machine-checked source text.

## Original question and remaining scope

Source: S. J. Willson, *Unique reconstruction of tree-like phylogenetic networks from distances between leaves*, Bulletin of Mathematical Biology **68** (2006), 919–944, [DOI](https://doi.org/10.1007/s11538-005-9044-x). The robustness direction appears in the introduction, p. 923; Section 5 specifies the full TOM restrictions and the base requirement. The full author manuscript is available [here](https://studylib.net/doc/10763088/unique-reconstruction-of-tree-like-phylogenetic-networks-...). The source's exact-distance reconstruction theorem is prior work; this package supplies a size-independent perturbation guarantee and explicit stable weight estimates.

Targeted primary-source and later-title searches on 2026-11-29 found the original exact reconstruction and related 2007–2013 reconstruction work, but did not identify a previously proved TOM perturbation radius. This is not a complete priority review. We do not claim that `1/6` is the optimal radius. Removing required base observations, inferring an unobserved root, and proving guarantees for a different stochastic distance model remain outside the result.

This draft was prepared with GPT-6 Astra Pro using OpenAI Codex. Lean checks the stated proofs; there has been no external mathematical review. The package is prepared for Palomar review; no journal or Palomar submission has been made.
