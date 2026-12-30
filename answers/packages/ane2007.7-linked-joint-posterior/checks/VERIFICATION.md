# Verification record

## Model checks

A chromosome is identified by its population and descendant vector. Nonempty, disjoint carriers prevent a split, merger or population relabelling from accidentally collapsing distinct chromosomes. In particular, two chromosomes carrying disjoint loci are still eligible to merge if their populations agree. Omitting those events would change later linkage.

The terminal rule waits for one common carrier. Above a marginal root, toggling the whole column is invisible to even masks and preserves a fair root bit. The active-state clock budget covers graph events and twice the attempted flip rate, including empty blocks. The lifted matrix redistributes mass without changing a graph row sum. Its transform has the explicit diagonal loss. This supplies a nonnegative model before any inversion of signed coefficients.

At the final boundary, positive pair rates ensure a route of strictly decreasing chromosome count. The rank argument supplies a common contracting power. The absorption series identifies the solution with the sum over finite terminal paths. The finite epochs mix powers by either Poisson or geometric weights. Exponential-date integration uses a summable bound on the absolute integral of each term. Tilting an epoch changes its weight as well as its continuation probability. Normalize a posterior age transform by the ordinary evidence.

The clock calculation tracks the carriers of two tips at one locus. Recombination never separates tips already on the same carrier at that locus. Only merging the focal carriers can join them, with their unordered pair rate. The epoch-level survival sum applies on the closed set of states with the assigned population labels. Divergence balls recover a dated topology through pair moments for a fixed species history.

## Arithmetic tests

[verify.py](verify.py) enumerates the reachable linked-trio states and groups them by marginal partitions, populations and records. Recombination and coalescences of disjoint material may cycle inside a block. Exits between active blocks reduce the total number of marginal carriers. The program solves for integrated residence times in each block and checks the linear residuals.

At fixed split ages the finite epochs use truncated Poisson sums with bounded means and the root uses a floating-point solve. Checks include nonnegativity, mass, the marginal species-trio topology law, the pair sign moment, the zero-recombination constraint and posterior symmetry. The printed floating-point values are numerical checks.

[exact.py](exact.py) uses rational arithmetic for independent exponential epoch priors. It compares the linked joint moment of a sample pair with a separate first-event calculation indexed by the number of double carriers. In that calculation, write `g = 1 / (1 + 4ν)` and let `a_b` denote the joint moment before either locus has coalesced when `b` chromosomes carry both loci. At pair rate one, flip rate `ν` and cut rate `ρ`, the recursions are

```text
(6 + 8ν) a₀      = 2g + 4a₁
(3 + ρ + 8ν) a₁  = 2g + a₂ + ρa₀
(1 + 2ρ + 8ν) a₂ = 1 + 2ρa₁
```

The same program checks exact linear residuals in the trio, all entries of the pattern and topology table, the analytic marginal probabilities, the joint mode, the expected fraction of genes with the focal cherry, and the tilt at unit argument for the root age. The reported decimals use conversion only for display.

## Proof checks

The [statement map](../docs/FORMALIZATION.md) gives the hypotheses represented by the Lean declarations. The Challenge imports definition modules and contains the intentional proof holes. The Solution applies checked library proofs. The declaration audit follows the library terms and checks the axiom set against `propext`, `Classical.choice` and `Quot.sound`. Comparator checks the exported terms with Lean, verified Con-Ron and NanoDa. The numbered manuscript references and the dependencies between labelled proofs use the same [route table](../docs/paper_routes.tsv). The Python examples are independent of the kernel checks.
