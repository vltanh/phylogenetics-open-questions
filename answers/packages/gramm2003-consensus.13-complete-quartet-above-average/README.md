# Complete quartet consistency above average

Gramm’s fifth question in §6.7, catalogue question gramm2003-consensus.13, asks whether, given one quartet on each four-set, one can decide in fixed-parameter time if a tree displays at least $m/3+k$ votes. The answer is yes. This project proves a quantitative bound directly on complete profiles and gives a sampler that returns a witness. The companion draft [Quartet consistency above the random-tree baseline](../chor2001.3-quartet-above-average/README.md) already gave the same subexponential decision dependence as a consequence of its general weighted algorithm. [Original dissertation](https://d-nb.info/973911271/34) · [Manuscript](paper.pdf) · [TeX](paper.tex)

Let $h=\lfloor n/4\rfloor\ge1$ and $a_h=2^{1-h}\binom{h-1}{\lfloor(h-1)/2\rfloor}$. Every complete profile has a proper binary tree displaying at least

$$
m/3+(ha_h)^4/24 \ \ge\ m/3+h^2/96.
$$

The proof assigns taxa to four cohorts and compares two fully resolved trees after choosing signs independently within each cohort. Taking the signed average over the 16 global cohort flips isolates each transversal vote. The mean absolute coefficient is $4/3$, and majority correlation controls the absolute mean of the resulting multilinear form.

A deterministic kernel answers yes when $96k\le h^2$. Otherwise it retains at most $4\lfloor\sqrt{96k-1}\rfloor+3$ taxa. The exact subset algorithm gives $2^{O(\sqrt{k})}|I|^{O(1)}$ decision time. On inputs with $k\le(ha_h)^4/24$, the uniform two-tree sampler finds a witness in at most $3m$ draws in expectation. The worst-case sharpness of the exponent for complete profiles is open.

## Machine-checked statements

All declarations below are in the namespace `CompleteQuartets`.

| File | Checked statement |
| --- | --- |
| [QuartetTrees.lean](QuartetTrees.lean), [UniformQuartet.lean](UniformQuartet.lean) | Literal proper full binary trees, one matching per four-set, clade-based display, and the uniform-relabelling baseline. |
| [ScaffoldData.lean](ScaffoldData.lean), [ScaffoldTrees.lean](ScaffoldTrees.lean), [ScaffoldContrast.lean](ScaffoldContrast.lean) | Scaffold construction, full coverage and properness, per-row tree score difference, and its complete 16-flip projection. |
| [TensorMoments.lean](TensorMoments.lean), [TensorBound.lean](TensorBound.lean), [FlipProjection.lean](FlipProjection.lean) | Majority correlation, its absolute-mean inequality, all-degree multilinear extension, the elementary binomial square estimate, and contraction under flips. |
| [RowIndex.lean](RowIndex.lean), [ProfileGain.lean](ProfileGain.lean), [BalancedEntries.lean](BalancedEntries.lean) | Bijection between transversals and corresponding complete-profile rows, exact multilinear score contrast, and average absolute coefficient per indexed cell. |
| [CompleteKernel.lean](CompleteKernel.lean) | `expected_scaffold`, `complete_excess` and `square_cutoff` establish the expected bound, actual tree existence and threshold. |
| [Decision.lean](Decision.lean) | `kernel_correct` proves a Boolean kernel with an exhaustive fallback equivalent to existence of a proper tree on the entire label set. `retained_size` gives the integer taxon bound. |
| [WitnessSampling.lean](WitnessSampling.lean) | `sampling_chance` counts the layouts and signs which reach the target. At least a fraction $1/(3m)$ succeed under the exact bound. |
| [QuartetBellman.lean](QuartetBellman.lean) | `Bellman.counted_once`, `Bellman.total_eq_score` and `Bellman.optimal_score` connect one charge per vote with edge display, prove the subset optimum, and give an attaining tree. Theorems on fuel independence and subset counts bound the number of split candidates by $3^n$. |
| [OptimizedDecision.lean](OptimizedDecision.lean) | The profile has exactly one vote per support, giving the binomial row count. The optimized Boolean test combining the cutoff and Bellman value is equivalent to existence of a proper full tree attaining the requested score. |

The manuscript derives expected waiting time from independent trials and accounts for bit complexity. Python implements the efficient subset recurrence and the optional sampler. The executable and Lean implementations are checked separately.

## Reproduction

From this directory, with the pinned Lean toolchain and Mathlib available, run

```sh
lake build
lake env lean Audit.lean
python3 verify.py
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

[Audit.lean](Audit.lean) prints the axioms of the principal statements. The finite certificates use Lean kernel reduction. [verify.py](verify.py) evaluates every one of the 10,000 local cohort/bit patterns against the four-point distance rule. It checks the majority constants, the kernel bounds and all 246 complete profiles through five taxa, then compares optimal scores and returned witnesses on 24 seeded profiles on six to eight taxa. The reference enumerator ranges over unrooted trees by placing the root next to label zero. The dynamic program allows all root splits.

## Solver

[complete.py](complete.py) reads JSON on standard input. Taxa are numbered from zero. A row `[a,b,c,d]` votes for $ab\mid cd$. The input must contain one row on every four-set. For example,

```sh
python3 complete.py <<'JSON'
{"n":4,"rows":[[0,1,2,3]],"k":0,"witness":true}
JSON
```

A decision needs no random bits. It can return a guaranteed minimum score from the binomial bound without running the dynamic program. With `"witness":true`, the solver samples actual trees where its expected trial bound applies and solves the remaining cases exactly. Tree leaves are taxon numbers and an internal node is the two-item list of its children. A returned degree-two root is suppressed on unrooting.
