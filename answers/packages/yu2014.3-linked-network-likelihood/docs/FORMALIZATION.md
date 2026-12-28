# Proof map

The [numbered statements](paper.pdf) use the [shared definitions](../lean/LinkedNetwork/Common.lean). The [Challenge](../lean/palomar/LinkedNetwork/Challenge.lean) imports only definitions. Each [Solution](../lean/palomar/LinkedNetwork/Solution.lean) target in `LinkedNetwork` uses the corresponding theorem of `LinkedNetwork.Proof`. See the [theorem table](theorem-map.tsv), [proof references](paper_routes.tsv) and [verification commands](../VERIFICATION.md).

| Paper label | Module | Target | Mathematical statement |
| --- | --- | --- | --- |
| `lem:representatives` | [Lineages](../lean/LinkedNetwork/Lineages.lean) | `representatives` | Each token has a unique lineage representative and a unique site representative. |
| `lem:cuts` | [Lineages](../lean/LinkedNetwork/Lineages.lean) | `cut_partition` | Within a lineage a cut identifies exactly the tokens on each side. |
| `lem:fusion` | [Lineages](../lean/LinkedNetwork/Lineages.lean) | `fusion` | An eligible coalescence combines exactly the selected lineages, including disjoint segments. |
| `lem:separate` | [Dispatch](../lean/LinkedNetwork/Dispatch.lean) | `separation` | Each family occupies a single place throughout initialization, routing and proposals. |
| `lem:dispatch` | [Dispatch](../lean/LinkedNetwork/Dispatch.lean) | `dispatch_all` | The lineage representative's parental draw sends every member to the same branch. |
| `thm:rootplace` | [Traversal](../lean/LinkedNetwork/Traversal.lean) | `reaches_root` | Every finite realization of the increasing parent schedule delivers all tokens to the root. |
| `lem:final` | [Absorb](../lean/LinkedNetwork/Absorb.lean) | `final_base` | Every proposal preserves both the base and inactive flag of a resolved token. |
| `thm:survival` | [Absorb](../lean/LinkedNetwork/Absorb.lean) | `survival` | A live token is cleared in one ancestral step with probability at least the refresh hazard. |
| `lem:marks` | [Mutation](../lean/LinkedNetwork/Mutation.lean) | `first_mark` | A pending base uses exactly the first accepted refresh on its backward path. |
| `lem:jc` | [Mutation](../lean/LinkedNetwork/Mutation.lean) | `jukes_cantor` | Poisson averaging of independent uniform refreshes gives the Jukes and Cantor kernel. |
| `lem:clock` | [Generator](../lean/LinkedNetwork/Generator.lean) | `clock_rate` | The proposal intensity is explicit and strictly positive for any finite token set. |
| `thm:generator` | [Generator](../lean/LinkedNetwork/Generator.lean) | `generator_identity` | Uniformization gives exactly the coalescence, break and nucleotide refresh generator. |
| `lem:contract` | [Law](../lean/LinkedNetwork/Law.lean) | `contract` | A finite averaging step preserves unit payoffs and uniform error bounds. |
| `lem:tail` | [Poisson](../lean/LinkedNetwork/Poisson.lean) | `poisson_tail` | The normalized Poisson tail from k onward is bounded by its unnormalized k term. |
| `thm:edge` | [Poisson](../lean/LinkedNetwork/Poisson.lean) | `edge` | Conditional Poisson averaging gives a finite law with a factorial error bound. |
| `thm:compose` | [Compose](../lean/LinkedNetwork/Compose.lean) | `compose` | A sequence of routing and edge operations adds its local error bounds. |
| `lem:vanishing` | [Compose](../lean/LinkedNetwork/Compose.lean) | `budget_limit` | Every fixed finite plan has vanishing truncation budget. |
| `thm:absorption` | [Root](../lean/LinkedNetwork/Root.lean) | `absorption` | The probability of any unresolved observation decays geometrically from every input. |
| `thm:root` | [Root](../lean/LinkedNetwork/Root.lean) | `ancestral` | The ancestral likelihood is a unit payoff certified by finite default-filled evaluation. |
| `thm:harmonic` | [Harmonic](../lean/LinkedNetwork/Harmonic.lean) | `harmonic` | The exact ancestral score is the unique unit solution of the first-step equations with observed boundary data. |
| `thm:likelihood` | [Likelihood](../lean/LinkedNetwork/Likelihood.lean) | `certificate` | For any network, the finite score has absolute error at most the explicit radius. |
| `thm:mass` | [Likelihood](../lean/LinkedNetwork/Likelihood.lean) | `mass` | Every finite evaluation and its exact limit assign total mass one to alignments. |
| `thm:records` | [Elimination](../lean/LinkedNetwork/Elimination.lean) | `records` | The finite linear system has a unique real solution and recovers every ancestral score. |
| `cor:exactroot` | [Elimination](../lean/LinkedNetwork/Elimination.lean) | `elimination` | Exact ancestral elimination leaves only the finite-edge error budget. |
| `lem:average` | [Stability](../lean/LinkedNetwork/Stability.lean) | `average` | Increasing nonnegative weights perturbs a unit average by at most the added mass fraction. |
| `lem:mean` | [Stability](../lean/LinkedNetwork/Stability.lean) | `mean_cost` | The additional mass fraction in a truncated exponential series is at most the mean increment. |
| `lem:phase` | [Regions](../lean/LinkedNetwork/Regions.lean) | `phase_bound` | The variation allowance bounds each finite routing, transport or branch calculation. |
| `thm:boxes` | [Regions](../lean/LinkedNetwork/Regions.lean) | `enclosure` | A corner score and computable allowance enclose every exact likelihood in the box. |
| `lem:cover` | [Interpolation](../lean/LinkedNetwork/Interpolation.lean) | `grid_cover` | The explicit product grid covers the continuous parameter rectangle. |
| `thm:mesh` | [Mesh](../lean/LinkedNetwork/Mesh.lean) | `mesh_bound` | A common tolerance controls the error on every cell of every resolution. |
| `thm:prune` | [Fit](../lean/LinkedNetwork/Fit.lean) | `prune` | A certified lower bound above the upper bound of a box strictly excludes all its candidates. |
| `thm:precision` | [Fit](../lean/LinkedNetwork/Fit.lean) | `precision` | A finite family of parameter rectangles admits common truncation and grid tolerances. |
| `thm:fit` | [Fit](../lean/LinkedNetwork/Fit.lean) | `fit` | Every grid maximizer competes with every continuous point of every candidate topology. |
| `thm:global` | [Fit](../lean/LinkedNetwork/Fit.lean) | `global_search` | Finite grid trials suffice for any positive absolute likelihood deficit. |
| `lem:balance` | [Linkage](../lean/LinkedNetwork/Linkage.lean) | `balance` | The reduced two-site first-event equations force the joint Laplace moment. |
| `thm:linkage` | [Linkage](../lean/LinkedNetwork/Linkage.lean) | `linkage` | The constant alignment probability strictly decreases with the crossover rate and exceeds its independent-site value. |
| `ex:pair` | [Linkage](../lean/LinkedNetwork/Linkage.lean) | `pair_values` | At refresh rate one half the linked, crossover and independent probabilities are distinct. |

The process is defined by Poisson proposal averages on an increasing parent table, per-chromosome parental choices and an infinite ancestral limit. The finite realization theorem uses arbitrary branch event lists and routing draws. Its deterministic transitions are the events averaged by the likelihood operators. The JC69 identity averages the refresh probabilities on a fixed path. The stochastic interpretation by independent clocks is explained in the manuscript.

The [grid search](../lean/LinkedNetwork/Fit.lean) compares the same token-indexed data on any finite family of domains. A domain interpolates between coordinate endpoints. Using a common observational design across competitors and choosing biologically admissible inputs are responsibilities of the experimental design. The tolerance measures absolute likelihood loss.

The [pair calculation](../lean/LinkedNetwork/Linkage.lean) proves the joint moment from the displayed reduced balance equations. Its reduction by the number of double chromosomes is mathematical context in the paper. The [tests](../checks/verify.py) compare the predictions to independent full partition calculations. The Python data structures, linear elimination, grid enumeration and numerical examples are executable checks outside Lean.
