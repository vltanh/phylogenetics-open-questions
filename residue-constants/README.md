# Rational leading constants for extremal leaf-induced shapes

The draft *The exponential growth constant for leaf-induced shapes of a rooted binary tree* asks for the ten constants in the asymptotic formula for the largest deck of distinct leaf-induced shapes across all sample sizes. For each residue j its growth theorem proves that S(10t + j)/65ᵗ converges to a positive constant cⱼ. This draft proves that **each cⱼ is rational and its reduced denominator has prime factors only among 2, 5 and 13**. The ten exact numerical values remain open. [Draft paper](paper.pdf) · [LaTeX source](paper.tex) · [Preceding growth theorem](../clifton2025.3-leaf-induced-growth/README.md)

The previous bounded-core theorem reduces a maximizing subsequence to finitely many positions for repeated ten-leaf periods. In a fixed template, a join of two growing children is bounded above by the product of their deck sizes to leading order. Assigning different growth rates to the two branches realizes that product. The manuscript gives rational formulas for the other ways of building the template. These formulas express each global optimum as the value of some finite template.

## Exact results for a fixed seed

For a rooted tree T let P attach one period, and let U = P²(T). In the deck of U, for each of the nine shapes a induced by the six-leaf side tree, count the larger continuations b for which (a,b) is absent. Here a continuation lies outside the set of nine shapes. Write q(U) for the sum of these counts. Then every k ≥ 0 satisfies

$$
8S(P^k U)=8S(U)+(65^k-1)q(U).
$$

This gives the exact leading coefficient q(U)/(8·65²) for every finite seed. Searching all seeds through fifteen leaves gives the following certified lower bounds for the global constants, in residue order.

| j | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Lower bound | 293/520 | 421/520 | 677/520 | 1061/520 | 121/40 | 457/104 | 2733/520 | 4421/520 | 109/8 | 181/8 |

## Verification

[ResidueConstants.lean](ResidueConstants.lean) proves saturation after two periods, the exact update for a covered alphabet, the geometric recurrence, and the real limit for the actual deck of any rooted binary seed, and the resulting lower bound for the corresponding global residue constant. The main declarations in `LeafGrowth.ResidueConstants` are `attachment_exact`, `period_step`, `pump`, `root_period_limit`, and `lower_residue`. The global theorem about maximizing templates is a manuscript proof and uses the bounded-core theorem from the preceding draft.

The project depends on the sibling clifton2025.3-leaf-induced-growth project and uses its pinned Lean 4.35.0 toolchain. From this directory:

```sh
lake exe cache get
lake build
python3 verify.py --max-leaves 15
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
```

The Python checker uses the standard library. It cross-checks the finite-state update against explicit shape sets on every seed through six leaves and two periods. It then reports a witness seed for each lower bound.
