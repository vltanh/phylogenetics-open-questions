# When five taxa identify rate variation from pairwise sequence comparisons

[Draft paper](paper.pdf) · [LaTeX source](paper.tex) · [Gamma Lean proof](Calibration.lean) · [Rate-law and directed-path Lean proofs](Calibration/RateLaws.lean) · [Inference implementation](infer.py)

Three fixed anchor taxa and two further taxa generically identify an unknown one-parameter site-rate law from nine pair similarities. This holds at each fixed true parameter, for almost every choice of positive lengths on each binary topology. The paper gives matching lower bounds for equal-input models and extends reconstruction to different substitution processes on different edges.

| Model | Result |
| --- | --- |
| Continuous gamma, Yang discrete gamma, mean-one lognormal, Weibull, inverse Gaussian, invariant plus one active rate | Five taxa / nine pairs suffice. Four taxa, or any fixed eight-pair design on five taxa, admit open ambiguity on some topology. The lower bounds hold at every interior shape or fraction, including every fixed discrete category count of at least two. |
| Continuous gamma, inverse Gaussian, invariant plus one active rate | On a nondegenerate first quartet and fixed attachment, at most two fifth-leaf pendant lengths preserve a false candidate. Each model attains two. |
| A countable union of smooth normalized rate families of dimension at most d | Three anchors and d + 1 probes suffice, using 3d + 6 scalar readings. Optional invariant mass adds one dimension. A single fit can allow an unknown family or discrete gamma category count. Labels giving the same physical law are equivalent. |
| Commuting branch-specific reversible generators with common stationary distribution | Sparse pair tables calibrate the law. Complete pair tables identify the unrooted tree and the integrated generator on every edge, including with unknown common eigenbasis or changing order of decay rates. |
| Noncommuting branch-specific reversible generators sharing a slow direction | The largest eigenvalue of the symmetrized, whitened pair table on the nonstationary subspace calibrates the law and reconstructs the tree in slow-mode units. |
| Known binary partition with symmetric rates of switching classes on each edge | Raw sign correlations calibrate the law and reconstruct the unrooted tree in character units. Within-class dynamics can be nonreversible and nonstationary. The root may depend on the site rate. For branch-specific K3P, three characters recover all three integrated intensities per edge under this arbitrary-root assumption. |

The sparse design calibrates the law. Recovering the whole tree and its edge parameters uses complete pairs. If m probes are available and the three anchor readings are intact, maximum agreement also recovers the law after e arbitrary probe-block errors and s erasures whenever 2e + s < m − d. The companion [finite-rate study](../finite-rate-pairwise/) obtains earlier bounds for finite mixtures and [the F81 study](../f81-gamma-invariant/) treats full quartet patterns.

## Run

Use Python 3.10 or later with NumPy and SciPy. FASTA input needs at least five uniquely labelled aligned sequences, six when fitting gamma shape and invariant fraction together. The program pools stationary frequencies and discards columns with any character outside the requested alphabet.

~~~sh
python infer.py alignment.fa --model f81
python infer.py alignment.fa --model gtr --alphabet ACGT
python infer.py alignment.fa --categories 4 --shape-bounds 0.3 5
python infer.py alignment.fa --categories 4 --invariant-max 0.2 --grid-size 11
python infer.py alignment.fa --rates lognormal --shape-bounds 0.2 1.5
python infer.py alignment.fa --rates weibull --model shared-slow
python infer.py alignment.fa --rates inverse-gaussian --model commuting
python infer.py alignment.fa --rates inverse-gaussian --model k3p
python infer.py alignment.fa --rates invariant --model binary-contrast --positive-states AG
~~~

FASTA mode returns a Newick tree, rate parameters, fit residual and clipping counts. F81 and homogeneous GTR also return a normalized generator. The default gamma shape interval is 0.05 to 50. The first seven records are the default calibration anchors. Set `--anchors` to change the number. Positive `--invariant-max` fits invariant mass on the indicated interval and must lie below every observed slow-mode similarity. `--categories 0` denotes continuous gamma. A positive count of at least two selects Yang's discretization. The specified-count and invariant-site fits use a numerical grid with local refinement.

For the other one-parameter laws, `--shape-bounds` sets bounds on inverse Gaussian variance (default 0.01–10), lognormal log standard deviation (0.05–2), Weibull shape (0.35–5), or invariant mass with one active rate (0–0.99, intersected with admissible values). Lognormal and Weibull use fixed 192-node quadrature, inverse bisection, and a parameter grid with local refinement. The finite grid and quadrature give numerical approximations. Unknown-family selection and the corrupted-probe decoder are population results in the paper.

For `--model commuting` the output contains an integrated generator per edge, identified by one side of its split. The implementation stores the projected pair matrices and reports clipped eigenvalues and negative fluxes. For `--model k3p` the supplied alphabet order corresponds to binary labels 00, 01, 10, 11. Each edge record gives the integrated XOR intensities in order 01, 10, 11 and their sum in expected substitutions. Its Newick lengths are in first-character units. For `--model binary-contrast` specify states assigned +1 with `--positive-states`. This assumes every state on a given branch has the same total rate of switching sign. Shared-slow and binary-contrast output weighted edge lengths.

For nine scalar measurements, use a JSON object with keys `12`, `13`, `14`, `15`, `23`, `24`, `25`, `34`, `35`. Values are slow-mode similarities in (0,1). For F81 these are one minus the mismatch proportion divided by one minus the sum of squared equilibrium frequencies. For gamma this mode ranks the isolated positive shapes from quartet 1234 by their residuals on both quartets. On generic population data exactly one candidate has zero residual. On a degenerate quartet the solver can report no isolated root. The default search in this mode covers all positive shapes.

~~~sh
python infer.py readings.json --nine-pairs
python infer.py readings.json --nine-pairs --rates inverse-gaussian
python infer.py readings.json --nine-pairs --rates weibull --shape-bounds 0.4 3
~~~

Inverse Gaussian and invariant-only calibration enumerate at most three first-quartet formulas and use all nine readings to rank admissible solutions. Without explicit bounds the sparse algebraic fit covers the entire admissible range. Sparse lognormal and Weibull calibration report the best numerical fit within the chosen range.

## Reproduce

~~~sh
lake exe cache get
lake build
python verify.py --replicates 40
python verify_models.py --replicates 40
pdflatex paper.tex
pdflatex paper.tex
~~~

Lean 4.19.0 and mathlib are pinned. `five_leaf_gamma` proves almost-everywhere uniqueness of the shape from the nine gamma similarities in normalized tree coordinates. `six_exceptions` counts the six possible exceptions before the four-point inequality is applied. `two_envelope_ties` gives the sharper upper-envelope count under a single-crossing hypothesis. `quartet_collision` verifies the rational collision, and `rank_certificate_1` and `rank_certificate_2` check integer left inverses for the minors in the eight-pair lower bound. The manuscript proves the embeddings in the full tree model, the single-crossing application and sharpness witnesses, neighborhood ambiguity, general-family identification and statistical consistency.

The verification script checks exact witnesses, population recovery for continuous and four-bin laws with optional invariant sites, and both FASTA modes. It then reproduces the two seven-taxon simulation tables. These are simulations on specified trees. On the short-internal-edge design with 2,000 sites, estimated gamma recovered 13/40 trees and oracle gamma recovered 19/40. With 20,000 sites both recovered 40/40. The homogeneous correction recovered 0/40 at both lengths. The generic theorems allow exceptional branch lengths and weak conditioning near them.


The extended Lean file proves compact moment determinacy, `laplace_translation_identifies` for mean-one probability laws, the two closed-form quartet identities, the Kimura linear inversion and `ancestral_sign_correlation` for arbitrary finite directed paths. Analytic continuation, the smooth incidence theorem, sharpness for the named distributions and the general branch-matrix results have manuscript proofs.

The extended verification uses independent adaptive integration for the four new rate fits, exact rational checks of the two invariant-site placements, and population examples with commuting, noncommuting and directed nonstationary generators. A seven-taxon branch-specific Kimura simulation with inverse Gaussian variance 0.8 recovered every split in 40/40 replicates at 5,000 and at 50,000 sites. Median fitted variance was 0.411 and 0.712, respectively. These figures concern the specified simulated tree.
