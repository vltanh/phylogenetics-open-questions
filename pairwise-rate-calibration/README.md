# When five taxa identify rate variation from pairwise sequence comparisons

[Draft paper](paper.pdf) · [LaTeX source](paper.tex) · [Lean proof](Calibration.lean) · [Inference implementation](infer.py)

On every positive binary substitution-tree topology, for every fixed stationary irreducible reversible generator and every fixed continuous gamma shape, almost every branch-length vector has the following property. Two overlapping quartets on five taxa determine the gamma shape from nine pairwise similarities. With the shape known, all pair tables recover the unrooted tree, its branch lengths and the normalized generator.

| Result | Scope |
| --- | --- |
| Five taxa are necessary and sufficient | Every prescribed true gamma shape has an open set of ambiguous four-taxon equal-input trees. |
| Nine of ten pairs are necessary and sufficient on five taxa | Any choice of nine works generically. Every fixed eight-pair design admits open ambiguity on some topology. The nine readings calibrate the shape. Reconstruction of the whole metric uses all pairs. |
| At most two exceptional fifth pendant lengths | Fix a nondegenerate four-leaf backbone and attachment. At most two positive fifth-leaf lengths can preserve a false shape on the nine readings. An exact example attains two. |
| Broader rate laws | A family of dimension at most d with the smoothness and definability conditions in the paper is generically identifiable on d + 4 taxa. This includes countable unions with the same dimension bound. |

Under Yang's conditional-mean discrete gamma, five taxa suffice even when the number of categories is unknown (at least two). Six suffice when the invariant fraction is also unknown. The general-family argument includes mean-one inverse Gaussian laws and finite free mixtures. The companion [finite-rate study](../finite-rate-pairwise/) already obtains the principal finite-mixture upper bounds and gives smaller bounds for generators with two distinct positive decay rates. This draft's sharp thresholds apply even to one-mode models such as F81, JC and symmetric binary substitution. The companion [F81 study](../f81-gamma-invariant/) uses full quartet patterns.

## Run

Use Python 3.10 or later with NumPy and SciPy. FASTA input needs at least five uniquely labelled aligned sequences, six when fitting an invariant fraction. The program pools stationary frequencies and discards columns with any character outside the requested alphabet.

~~~sh
python infer.py alignment.fa --model f81
python infer.py alignment.fa --model gtr --alphabet ACGT
python infer.py alignment.fa --categories 4 --shape-bounds 0.3 5
python infer.py alignment.fa --categories 4 --invariant-max 0.2 --grid-size 11
~~~

FASTA mode returns a Newick tree, gamma shape, invariant mass, normalized generator, empirical stationary frequencies, fit residual, and clipping counts. The default shape interval is 0.05 to 50. The first seven records are the default calibration anchors. Set `--anchors` to change the number. Positive `--invariant-max` fits invariant mass on the indicated interval and must lie below every observed slow-mode similarity. `--categories 0` denotes continuous gamma. A positive count of at least two selects Yang's discretization. The specified-count and invariant-site fits use a numerical grid with local refinement.

For nine scalar measurements, use a JSON object with keys `12`, `13`, `14`, `15`, `23`, `24`, `25`, `34`, `35`. Values are slow-mode similarities in (0,1). For F81 these are one minus the mismatch proportion divided by one minus the sum of squared equilibrium frequencies. This mode ranks the isolated positive shapes from quartet 1234 by their residuals on both quartets. On generic population data exactly one candidate has zero residual. On a degenerate quartet the solver can report no isolated root. The default search in this mode covers all positive shapes.

~~~sh
python infer.py readings.json --nine-pairs
~~~

## Reproduce

~~~sh
lake exe cache get
lake build
python verify.py --replicates 40
pdflatex paper.tex
pdflatex paper.tex
~~~

Lean 4.19.0 and mathlib are pinned. `five_leaf_gamma` proves almost-everywhere uniqueness of the shape from the nine gamma similarities in normalized tree coordinates. `six_exceptions` counts the six possible exceptions before the four-point inequality is applied. `two_envelope_ties` gives the sharper upper-envelope count under a single-crossing hypothesis. `quartet_collision` verifies the rational collision, and `rank_certificate_1` and `rank_certificate_2` check integer left inverses for the minors in the eight-pair lower bound. The manuscript proves the embeddings in the full tree model, the single-crossing application and sharpness witnesses, neighborhood ambiguity, general-family identification and statistical consistency.

The verification script checks exact witnesses, population recovery for continuous and four-bin laws with optional invariant sites, and both FASTA modes. It then reproduces the two seven-taxon simulation tables. These are simulations on specified trees. On the short-internal-edge design with 2,000 sites, estimated gamma recovered 13/40 trees and oracle gamma recovered 19/40. With 20,000 sites both recovered 40/40. The homogeneous correction recovered 0/40 at both lengths. The generic theorems allow exceptional branch lengths and weak conditioning near them.
