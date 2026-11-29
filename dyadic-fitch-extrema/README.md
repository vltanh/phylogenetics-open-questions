# The worst binary Fitch root-support count at dyadic leaf numbers

For any binary character, the perfect tree is the **unique** rooted topology maximizing the minimum number of copies of a state needed for a singleton parsimony call at the root when there are 2ʲ leaves. Its minimum is Fⱼ₊₂, where F₀ = 0 and F₁ = 1. Steel and Charleston obtained the perfect-tree Fibonacci count. The theorem here compares it with every competing topology and identifies all equality cases. [Paper](paper.pdf) · [TeX source](paper.tex) · [Original question in the draft *When Fitch root-support counts stabilize*](../steel1995.1-fitch-minimum-support/paper.pdf)

Let E₂(n) denote the worst minimum, let φ = (1 + √5)/2, and put α = log₂ φ. The ratio E₂(n)/n^α converges along powers of two to **C = φ²/√5 = 1.17082039…**. This is its upper limit over all n. The ratio fails to converge along all leaf counts.

For any positive integer s, write s = (1 + θ)2ᵏ with 0 ≤ θ ≤ 1. On the ray n = s·2ʲ the upper limit is at most C(1 − θ + θφ)/(1 + θ)^α. When 0 < θ < 1 this is strictly less than C. On the three-leaf ray the lower limit is at least 1.0921510 and the upper limit at most 1.1566065, with these decimals rounded for display. The exact constants are in Theorem 4.2. The existence of a separate limit on each non-power ray and the leading-constant problem for alphabets of three or more states remain open.

## Mathematical and formal scope

The underlying Fitch operation returns the intersection of two child messages when it is nonempty and their union otherwise. The definitions imported from the arbitrary-tree Fitch support project give actual leaf colourings and actual singleton-root witnesses. A shape records an arbitrary rooted binary branching pattern. Leaf labels have no role in the optimization because every assignment is allowed. [Arbitrary-tree development](../arbitrary-tree-fitch-support/README.md)

| Paper | Lean declarations, hypotheses and conclusions |
| --- | --- |
| Binary caps and Theorem 2.1 | [DyadicFitch.lean](DyadicFitch.lean) proves `x_fork`, `y_fork` and `perfect_xy` from the attained cap recurrence of the arbitrary-tree project. For every shape T and every nonnegative j, `supporting_lines` gives the two integer affine bounds on x(T) and x(T)+y(T). [Extremum.lean](Extremum.lean) gives `y_fork_line` for every internal root. |
| Theorem 3.1 | [Extremum.lean](Extremum.lean) proves `binary_cost` and `literal_extremum` for any finite two-element alphabet and target. [Rigidity.lean](Rigidity.lean) proves `literal_unique` for every shape with 2ʲ leaves. Its minimum equals the worst minimum if and only if the shape equals the height-j perfect tree. |
| Theorem 4.1, dyadic limit | [Asymptotics.lean](Asymptotics.lean) proves `interpolation` for positive n with n = (1 + θ)2ʲ, and `dyadic_limit` as a real filter limit for the maximum on the actual two-state alphabet. `chord_strict` proves the strict interior inequality. |
| Theorem 4.1, all orders and every ray | [Phases.lean](Phases.lean) proves `global_envelope` for n ≥ 1, `global_limsup` at infinity, and `ray_limsup` for s = (1 + θ)2ᵏ and 0 ≤ θ ≤ 1. [Separation.lean](Separation.lean) proves `strict_ray` for interior θ, and `no_common_limit` states that no real number is the limit over all integer leaf counts. |
| Theorem 4.2 | [Separation.lean](Separation.lean) proves `three_ray_witness` for every j, constructs the corresponding lower bound for the maximum, and proves both explicit limiting bounds and the strict gap from C in `three_ray_bounds`. |

Every numbered theorem is kernel-checked without additional mathematical hypotheses. The numerical values printed for the first eight three-leaf-ray maxima are independent finite computations. They do not imply an exact expression for the whole ray.

## Reproduce

Keep this directory next to the canonical `arbitrary-tree-fitch-support` project. The Lake manifest pins Mathlib and the toolchain to Lean 4.37.0-rc1.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
python3 verify.py
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

The independent Python verifier uses the standard library. Its first test evaluates literal Fitch messages for every binary character on all unordered tree shapes through ten leaves, totalling 192 shapes and 131,726 character assignments. Its second test computes all nondominated profiles through 512 leaves and checks the supporting inequalities. All analytic statements and all equality cases follow from the general Lean proofs.
