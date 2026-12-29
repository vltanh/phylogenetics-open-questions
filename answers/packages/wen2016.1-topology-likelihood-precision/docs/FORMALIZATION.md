# Proof map

The [paper](paper.pdf) uses the [definitions in Core](../lean/NetworkPrecision/Core.lean) and [Common](../lean/NetworkPrecision/Common.lean). Each target has prefix `NetworkPrecision.` and its library proof has prefix `NetworkPrecision.Proof.`. See the [machine-readable table](theorem-map.tsv) and [verification commands](../VERIFICATION.md).

| Paper label | Module | Target | Mathematical statement |
| --- | --- | --- | --- |
| `lem:display` | [Display](../lean/NetworkPrecision/Display.lean) | `switching_display` | The switched traversal collects exactly the nonempty descendant clades defined by paths along the chosen parent edges. |
| `thm:domination` | [Domination](../lean/NetworkPrecision/Domination.lean) | `weighted_minorization` | A measurable rectangle of clocks and routes supplies a common mass for every topology. Only clocks above internal tree vertices constrain the rectangle. |
| `thm:law` | [Domination](../lean/NetworkPrecision/Domination.lean) | `weighted_law` | The topology and switching masses sum to one. The protected mass bounds total variation and each individual deviation. |
| `thm:tv` | [Fair](../lean/NetworkPrecision/Fair.lean) | `finite_length_coupling` | Equal route probabilities give the all-edge product and union bounds. |
| `cor:marginal` | [Fair](../lean/NetworkPrecision/Fair.lean) | `marginal_switch_bound` | The marginal mass error obeys the sum bound. |
| `lem:times` | [Precision](../lean/NetworkPrecision/Precision.lean) | `integer_gap_lengths` | The index calendar gives age zero to tips and a uniform edge-duration floor. |
| `thm:gap` | [Precision](../lean/NetworkPrecision/Precision.lean) | `scaled_likelihood_gap` | The likelihood is within one eighth of a switching unit of the fair switch probability. |
| `cor:relative` | [Precision](../lean/NetworkPrecision/Precision.lean) | `relative_evaluation_decides_containment` | A quarter-relative estimate crosses the prescribed threshold exactly for positive switch count. |
| `cor:absolute` | [Precision](../lean/NetworkPrecision/Precision.lean) | `absolute_evaluation_decides_containment` | The same test works within one eighth of a switching unit. |
| `thm:count` | [Precision](../lean/NetworkPrecision/Precision.lean) | `recover_count` | Nearest-integer rounding gives the exact switch count. |
| `cor:display` | [Precision](../lean/NetworkPrecision/Precision.lean) | `display_count` | The count uses the clades defined by paths, with all switch vectors counted separately. |
| `thm:tails` | [Scores](../lean/NetworkPrecision/Scores.lean) | `weighted_sampling` | The weighted score integral and its finite sum agree. The empirical mean has exponential additive and relative tails. |
| `cor:additive` | [Scores](../lean/NetworkPrecision/Scores.lean) | `additive_sampling_bound` | The fair-inheritance sample budget bounds additive failure for any bounded score. |
| `cor:indicator` | [Scores](../lean/NetworkPrecision/Scores.lean) | `indicator_relative_sampling_bound` | A positive indicator mass floor gives the prescribed relative sample budget. |
| `thm:batch` | [Loci](../lean/NetworkPrecision/Loci.lean) | `joint_sampling` | Independent joint replicates have the product as their mean and satisfy the additive tail. |
| `thm:factors` | [Loci](../lean/NetworkPrecision/Loci.lean) | `factor_sampling` | A union bound for separately estimated means controls the relative error of their product. |
| `thm:proposal` | [Poisson](../lean/NetworkPrecision/Poisson.lean) | `poisson_rejection` | A geometric proposal and rational acceptance weight give the normalized Poisson law and a uniform acceptance floor. |
| `lem:thinning` | [Poisson](../lean/NetworkPrecision/Poisson.lean) | `poisson_survival` | The probability generating series gives the no-success probability under thinning. |
| `lem:split` | [Poisson](../lean/NetworkPrecision/Poisson.lean) | `poisson_split` | A binomial split factors into independent Poisson weights. |
| `thm:timeout` | [Poisson](../lean/NetworkPrecision/Poisson.lean) | `timeout_bound` | Agreement below a cost cutoff controls the mean shift and the additive risk of independent capped replicates. |

## How the proofs connect

* [Network](../lean/NetworkPrecision/Network.lean) obtains the parent-list cases and the bound on incoming lineages at a vertex from the binary degree conditions. [Process](../lean/NetworkPrecision/Process.lean) unfolds the finite ancestral traversal and reduces mergers for short lists. [Paths](../lean/NetworkPrecision/Paths.lean) and [Pending](../lean/NetworkPrecision/Pending.lean) characterize the lineages waiting at a vertex by the paths from processed children. [Display](../lean/NetworkPrecision/Display.lean) follows this invariant to the root.
* [Couple](../lean/NetworkPrecision/Couple.lean) treats the shifted comparisons and the first Kingman wait. [Traverse](../lean/NetworkPrecision/Traverse.lean) proves equality of simulations on the protected event, carrying a remaining-child bound over the fold. [Read](../lean/NetworkPrecision/Read.lean) and [Emission](../lean/NetworkPrecision/Emission.lean) prove measurability of the finite simulation. [Rectangle](../lean/NetworkPrecision/Rectangle.lean) embeds the route and clock sites into the coordinates of the finite probability cube and computes their joint law.
* [Moment](../lean/NetworkPrecision/Moment.lean) gives exponential Markov bounds on replicated scores. [Relative](../lean/NetworkPrecision/Relative.lean) uses convexity and a logarithmic inequality to get the exponent with denominator $2+z$. The joint replicate theorem integrates a bounded product directly. The factorwise theorem pulls the marginal risks back along measure-preserving projections.
* [Poisson](../lean/NetworkPrecision/Poisson.lean) formalizes the acceptance, thinning and splitting identities as sums and products. The timeout theorem applies on any probability space with measurable scores, integrable nonnegative cost and agreement when the cost is within budget.

## Interpretation

A topology is a finite family of clades. Vertex indices run from younger to older with the root last. The binary network probability space is a finite product of uniforms on $[0,1)$. The formal switch probability counts all choices, including ones at unused vertices. The shift of route coordinates implements probabilities in $[0,1]$, with unshifted coordinates for fair inheritance. The concentration inequalities use the bounded output of this draw map and remain valid as mathematical inequalities wherever the map is defined.

The graph equivalence between switch display and subdivision display on a common binary leaf set, the published NP-completeness result, the bit-cost analysis and the application of uniformization to the Python sampler are manuscript arguments. Lean proves the switched clade identity, the reduction inequalities and the probability identities. It does not verify the Python program, assign its source code an operational cost semantics, or prove the extension to multifurcations. The [source notes](SOURCES.md) identify the model and external results.
