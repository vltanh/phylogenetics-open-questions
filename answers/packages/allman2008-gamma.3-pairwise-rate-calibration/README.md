# Identifying gamma rate variation from three taxa without a molecular clock

Can an alignment tell a long branch from strong rate variation across sites? For stationary GTR+Γ4, the joint nucleotide counts at three distinct tips identify the gamma shape, normalized substitution matrix and branch lengths for every non-clock or clock tree. The estimator solves one monotone equation from pair and triplet correlations and then reconstructs an unrooted tree from the corrected pair distances.

[Draft paper](paper.pdf) · [LaTeX source](paper.tex) · [Triplet estimator](gamma_tripod.py) · [Lean proof components](Calibration/GammaTripod.lean) · [Reproduce the accuracy tables](benchmark_gamma.py)

## How accurate was the estimator?

The main benchmarks use **500 and 1,000 sites**, with 100 paired simulations per tree and length. On the short-internal-edge tree, pooling all seven taxa recovered **30.0% and 41.25% of true splits**, versus **2.75% at both lengths** with a constant-rate correction. Exact trees were rare even with known gamma shape (2/100 and 8/100). The fitted seven-anchor method recovered 1/100 and 8/100 on this tree, and 82/100 and 97/100 on the tree with longer internal edges. Failed fits count as zero recovered splits.

On a single calibration triple, mixed moments returned 91/100 parameter estimates at 500 sites and 99/100 at 1,000. On the fits returned, median branch errors were 0.273 and 0.178 expected substitutions per site. The 500-site 90th percentile was 3.377. Full-pattern likelihood on the same tripod returned every fit and had lower median errors at both lengths (0.188 and 0.151). Tables 1 and 2 in the paper report the short-alignment results. The longer-sequence controls are in the appendix.

## GTR+Gamma without a molecular clock

| Model and observations | What the population distribution identifies |
|---|---|
| GTR+Γ4, or any fixed continuous, conditional-mean or median gamma convention and known invariant fraction | **Every three-taxon tree with distinct tips** identifies the gamma shape, normalized generator and three arm lengths. The generator can be any irreducible reversible matrix on at least three states. Two tips are insufficient. |
| Branch-specific TN93, HKY85 or T92 with common stationary frequencies, fixed gamma convention and known invariant fraction | **Every three distinct tips** calibrate the shape even if each branch has its own transition and transversion exchangeabilities. Additional pair tables recover each integrated edge generator and the unrooted tree. |
| GTR with unknown invariant fraction and unknown category count, including continuous gamma as a candidate | **Any three of the four triplet marginals** identify the law and tree for almost every positive branch-length vector on each resolved quartet topology, for every fixed generator on at least three states. Three taxa can give exactly the same full joint distribution at different parameter values. |
| Binary with known invariant fraction and convention | Three distinct tips suffice with unequal stationary frequencies. Under symmetric substitution four suffice on every positive quartet, and three are insufficient. |

The fixed-convention result allows repeated substitution decays, zero exchangeabilities consistent with irreducibility, arbitrarily unequal branch lengths, and one zero arm. Two mixed three-tip moments and three pair correlations give a monotone equation for the gamma shape once a pair table supplies the spectral basis. A nonzero-skew contrast needs only one three-way moment. The homogeneous GTR and branch-specific TN93 conclusions even admit competing commuting reversible edge matrices with shared composition. Separate calendar times and lineage speeds require external information. [Proof and literature](gamma-tripod.tex) · [Lean proof components](Calibration/GammaTripod.lean) · [Draft PDF](paper.pdf)

~~~sh
python gamma_tripod.py alignment.fa --categories 4
python gamma_tripod.py alignment.fa --model tn93 --branch-specific
python gamma_tripod.py alignment.fa --fit-invariant --category-candidates 0 2 4 8
python gamma_tripod.py alignment.fa --anchors 7 --design skew --discretization median
python gamma_tripod.py binary.fa --design binary --alphabet 01
python verify_gamma_tripod.py
python verify_nonclock.py
~~~

The first three FASTA taxa supply the default calibration triple. The joint shape/invariant/category fit and the symmetric binary design use four anchors by default. Additional taxa enter the distance tree, and increasing `--anchors` pools more moment equations. The default shape interval is 0.1 to 20. The mixed and skew methods report failure when sampling error leaves no root in the interval. The joint fit reports the residual of every requested category count from a bounded numerical search. Zero denotes continuous gamma. The branch-specific output gives each edge matrix integrated over its lineage and a Newick tree in expected substitutions per site.

## What can be recovered using pairs alone?

Three fixed anchor taxa and two further taxa generically identify an unknown one-parameter site-rate law from nine pair similarities. This holds at each fixed true parameter, for almost every choice of positive lengths on each binary topology. The paper gives matching lower bounds for equal-input models and extends reconstruction to different substitution processes on different edges.

| Model | Result |
| --- | --- |
| Continuous gamma, Yang discrete gamma, mean-one lognormal, Weibull, inverse Gaussian, invariant plus one active rate | Five taxa / nine pairs suffice. Four taxa, or any fixed eight-pair design on five taxa, admit open ambiguity on some topology. The lower bounds hold at every interior shape or fraction, including every fixed discrete category count of at least two. |
| Continuous gamma, inverse Gaussian, invariant plus one active rate | On a nondegenerate first quartet and fixed attachment, at most two fifth-leaf pendant lengths preserve a false candidate. Each model attains two. |
| A countable union of smooth normalized rate families of dimension at most d | Three anchors and d + 1 probes suffice, using 3d + 6 scalar readings. Optional invariant mass adds one dimension. A single fit can allow an unknown family or discrete gamma category count. Labels giving the same physical law are equivalent. |
| Commuting branch-specific reversible generators with common stationary distribution | Sparse pair tables calibrate the law. Complete pair tables identify the unrooted tree and the integrated generator on every edge, including with unknown common eigenbasis or changing order of decay rates. |
| Noncommuting branch-specific reversible generators sharing a slow direction | The largest eigenvalue of the symmetrized, whitened pair table on the nonstationary subspace calibrates the law and reconstructs the tree in slow-mode units. |
| Known binary partition with symmetric rates of switching classes on each edge | Raw sign correlations calibrate the law and reconstruct the unrooted tree in character units. Within-class dynamics can be nonreversible and nonstationary. The root may depend on the site rate. For branch-specific K3P, three characters recover all three integrated intensities per edge under this arbitrary-root assumption. |

The sparse design calibrates the law. Recovering the whole tree and its edge parameters uses complete pairs. If m probes are available and the three anchor readings are intact, maximum agreement also recovers the law after e arbitrary probe-block errors and s erasures whenever 2e + s < m − d. The companion [finite-rate study](finite-rate-pairwise) obtains earlier bounds for finite mixtures and [the F81 study](../allman2008-gamma.1-f81-gamma-invariant) treats full quartet patterns.

## HKY85, T92, TN93 and GTR

Both FASTA estimators accept `--model hky85`, `t92`, `tn93` and `gtr`. TN93 denotes Tamura–Nei 1993. HKY85 returns the transition exchangeability relative to transversions. T92 also estimates GC content under complementary-base equality. TN93 returns separate A↔G and C↔T exchangeability ratios. GTR estimates the unrestricted stationary reversible generator, normalized to one expected substitution per unit length.

After calibration, an observable score from three aligned taxa separates inherited speed switching from its slow-mode-matched static law with the same generator on **every positive tripod**. It works through repeated base decay rates, including JC. With two distinct rates, one additional faster-mode reading already separates these same-generator predictions at any positive distance. These uniform-in-length results cover ordered reversible speed chains and Poisson redraws. Arbitrary finite reversible speed chains give generic tripod separation.

Under nonuniform HKY85, T92 and TN93, `--skew-channel` selects a nucleotide contrast with a nonzero stationary third moment, calibrates in that contrast, and reports its observed three-tip residual. In the population theorem a static rival may refit its entire GTR matrix if it must match one observed pair table and the calibrated contrast. This requires calibration within the combined candidate rate-law family. For any finite reversible clock of at most K speed states and two distinct base decay rates, K + m − 1 different positive path lengths exclude a refitted static matrix after calibrating a reference law with m atoms. Three distances suffice for two speed states, including at uniform base frequencies. A short alignment or nearly uniform frequencies can yield little empirical separation. [Derivations and proof](nucleotide.tex) · [Formalized algebra](Calibration/Nucleotide.lean)

~~~sh
python infer.py alignment.fa --model t92
python infer_covarion.py alignment.fa --model tn93 --process reset
python infer_covarion.py alignment.fa --model hky85 --skew-channel
python verify_nucleotide.py
~~~

## Rates that change along lineages

The [switching-model appendix](switching.tex) lets descendants inherit a changing site speed. The following are sufficient generic population counts for model parameters. Complete pairs recover the unrooted tree. Counts refer to distinct taxon pairs.

| Switching model | Taxa | Pair locations | Identified quantities |
| --- | ---: | ---: | --- |
| On/off with one active speed | 6 | 12 | Both switch rates |
| On/off with permanent gamma, lognormal, Weibull, or Yang gamma differences across sites | 7 | 15 | Both switch rates and the permanent rate law, including an unknown Yang bin count |
| All sites redraw speeds from a gamma law, or Yang gamma | 6 | 12 | Redraw rate and speed distribution |
| An unknown fraction of sites redraw speeds from a gamma law or specified-count Yang gamma | 7 | 15 | Switching fraction, redraw rate and speed distribution |

For the last model, two distinct substitution modes identify the switching fraction, redraw rate, and any normalized positive-variance speed distribution with finite fourth moment once its effective transforms are known. Finite-taxon calibration requires smooth finite-dimensional candidate families. The manuscript also gives an inverse for an arbitrary finite chain of dormant stages ending in one active stage. These stronger structural inverses are proved in the paper. For an arbitrary reversible clock with at most K hidden speed classes, 2K + 2 taxa and 6K pair readings calibrate the effective law. A single F81 triplet then detects switching generically. With two hidden speeds and two base decay modes, twelve first-mode readings plus three second-mode readings identify both speeds and both switching rates on six taxa. The alignment estimator implements the two-state and Poisson redraw families in the table with constant or gamma-distributed speeds, as applicable.

A static mixture can exactly reproduce the reference-mode pairs. For stationary F81 on DNA, including Jukes–Cantor, a single centered three-tip nucleotide moment separates switching from that matched static law on every positive tripod after calibration. For stationary symmetric binary data all three-tip distributions agree, and for every four positive pendants there is exactly one exceptional internal length for the four-sign comparison. A second GTR mode, or a single four-sign measurement on a resolved quartet, generically distinguishes the switching mechanism from that matched static model under the stated calibration assumptions. Formalized steps include finite-state moment identities, physical parameter inverses, the two-state quartet bridge formula, and the integral uniqueness bound in the renewal argument. [Switching Lean proof](Calibration/Switching.lean)

~~~sh
python infer_covarion.py alignment.fa --model sign --positive-states AG
python infer_covarion.py alignment.fa --model f81 --process reset
python infer_covarion.py alignment.fa --model gtr --active-rates discrete-gamma --categories 4
python infer_covarion.py alignment.fa --process reset --active-rates gamma --nodes 64
python infer_covarion.py alignment.fa --process reset --categories 4 --fraction-bounds 0.1 1 --joint
~~~

In the sign model the user specifies a symmetric binary projection; the DNA default is purines versus pyrimidines. The F81 model estimates unequal stationary frequencies and reports a three-tip comparison. The GTR model uses a stationary reversible base substitution process and reports its normalized generator. Hidden switching rates are per unit mean reference-mode decay. Pairwise and quartet-wise deletion accommodates incomplete taxa when coverage is independent of states and speeds. The program reports coverage, clipping, parameters reaching their search bounds, and residuals. In sign mode the default fit uses pairs alone. Its four-sign residual compares the inferred dynamics with the exactly pair-matched static law. Optional joint refinement fits pairs and quartets on the preliminary anchor topology, updates the clock parameters and rebuilds the complete distance tree. The joint residual is an in-sample fit statistic. Neither residual is a model-selection p-value.

With 14% independent missing characters, all 24 simulated seven-taxon trees were recovered in each of the on/off and redraw experiments. In the redraw case, the pair-only fit hit a search bound in 19/24 replicates. Joint refinement did so in 0/24. On the much shorter nine-primate alignment both pair-only models hit the bounds even after widening them.

~~~sh
python verify_switching.py --replicates 24
curl -L -o mtprim9.nuc https://raw.githubusercontent.com/abacus-gene/paml/220b4875e9d162198d689d1c7233d157edc2f354/examples/mtprim9.nuc
python verify_switching.py --mtprim9 mtprim9.nuc
~~~

## Extensions

[Discrete site rates from pairwise distributions](finite-rate-pairwise/README.md) answers the pairwise questions this paper leaves open. For almost every branch length, six taxa suffice for Yang's discrete gamma with an unknown invariant fraction, and 2K+3 for up to K freely placed positive rates.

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

Run `python benchmark_gamma.py` for Tables 1 and 2 (500 and 1,000 sites, 100 replicates per condition). Use `--sites 500` to select a length or `--long` to reproduce the earlier 30-replicate controls. The optional `--experiment figure` regenerates Figure 1 and requires Matplotlib.

~~~sh
lake exe cache get
lake build
python verify.py --replicates 40
python verify_models.py --replicates 40
pdflatex paper.tex
pdflatex paper.tex
~~~

Lean 4.19.0 and mathlib are pinned. `five_leaf_gamma` proves almost-everywhere uniqueness of the shape from the nine gamma similarities in normalized tree coordinates. `six_exceptions` counts the six possible exceptions before the four-point inequality is applied. `two_envelope_ties` gives the sharper upper-envelope count under a single-crossing hypothesis. `quartet_collision` verifies the rational collision, and `rank_certificate_1` and `rank_certificate_2` check integer left inverses for the minors in the eight-pair lower bound. The manuscript proves the embeddings in the full tree model, the single-crossing application and sharpness witnesses, neighborhood ambiguity, general-family identification and statistical consistency.

The verification script checks exact witnesses, population recovery for continuous and four-bin laws with optional invariant sites, and both FASTA modes. It reproduces the two supplementary seven-taxon F81 simulation tables. These are simulations on specified trees. On the short-internal-edge design with 2,000 sites, estimated gamma recovered 13/40 trees and oracle gamma recovered 19/40. With 20,000 sites both recovered 40/40. The homogeneous correction recovered 0/40 at both lengths. The generic theorems allow exceptional branch lengths and weak conditioning near them.


The extended Lean file proves compact moment determinacy, `laplace_translation_identifies` for mean-one probability laws, the two closed-form quartet identities, the Kimura linear inversion and `ancestral_sign_correlation` for arbitrary finite directed paths. Analytic continuation, the smooth incidence theorem, sharpness for the named distributions and the general branch-matrix results have manuscript proofs.

The extended verification uses independent adaptive integration for four fitted rate laws, exact rational checks of the two invariant-site placements, and population examples with commuting, noncommuting and directed nonstationary generators. A seven-taxon branch-specific Kimura simulation with inverse Gaussian variance 0.8 recovered every split in 40/40 replicates at 5,000 and at 50,000 sites. Median fitted variance was 0.411 and 0.712, respectively. These figures concern the specified simulated tree.
