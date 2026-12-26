# Proof map

The [paper](paper.pdf) concerns fully observed sites under a symmetric substitution model. [Main.lean](../lean/FixedTaxonLikelihood/Main.lean) exports statements from `FixedTaxonLikelihoodProof` in the namespace `FixedTaxonLikelihoodResult`. The Comparator targets use `FixedTaxonLikelihoodChallenge`. The [paper labels](paper_routes.tsv) match the proof dependencies written by [Audit.lean](../lean/scripts/Audit.lean).

## Lemma 1. Pruning and alphabets

[PruningDefs.lean](../lean/FixedTaxonLikelihood/PruningDefs.lean) represents rooted computations by a `Plan`. A tip includes its incident edge. An edge transforms a child message and a fork multiplies messages at a common parent. For a tree calculation, leaves carry their observed states and each edge uses its own coordinate. The formulas apply to every such plan. The paper explains the construction from a tree, the root position, resolution of a single edge and the distribution of parameters back along suppressed paths.

* `channel_compose` proves the degree-two suppression identity.
* `equality_key` classifies patterns by the least position of each observed state. `packed_site` equates compressed and full pruning as rational polynomials. `packed_likelihood` pools counts by key without multiplying a base by the class size.
* `site_bounds` proves nonnegativity on the cube and positivity when every attenuation is below one. `site_degree` bounds the total degree by the number of edge occurrences in the plan.

## Theorem 2. Rational threshold

`site_upper` bounds any site probability by $1/r$. For positive integers $a,b$, `threshold_length` proves that feasibility at $a/b$ implies $a r^N\le b$ and $N\le\lfloor\log_2 b\rfloor$. After the length test, `threshold_expansion` gives the packed product polynomial, its degree bound and evaluation identity. The bit cost of its construction and the fixed-dimensional real algebraic feasibility algorithm are manuscript arguments.

## Lemma 3. Stationary faces

`cleared_log_derivative` proves the coordinate derivative formula from the partial derivatives of the rational polynomials. `score_polynomial` realizes the numerator as a polynomial of degree at most $Dm-1$ for $m$ factors of degree at most $D$, with natural subtraction. `cube_maximum_stationary` uses positivity somewhere and positive counts on the observed list. It puts each global optimum on a stationary face and imposes no derivative condition on pinned coordinates.

`stationary_constancy` proves that the likelihood is constant along a finite chain of arcs in the stationary set of a face. Each arc is continuous on the closed unit interval and coordinatewise differentiable on its interior. The existence of such chains inside connected semialgebraic components comes from real algebraic geometry. [ArcDefs.lean](../lean/FixedTaxonLikelihood/ArcDefs.lean) makes the required coverage by stationary samples explicit in `Sampled`.

## Lemma 4 and Theorem 5. Comparison and attainment

* `compare_interval` compares factored scores given positive bases, an interval containing the log difference, a separation bound when the difference is nonzero, and interval width smaller than that bound. The [source guide](RESEARCH.md) identifies the real algebraic and logarithm results that supply these inputs.
* `samples_maximize` derives a winning sample under arc coverage. `interval_winner` then certifies a candidate exactly when every sample's lower log-difference bound against it is nonpositive. Ties correspond to intervals containing zero.
* `samples_capture_finite_attainment` needs only stationary membership of all optima and coverage of the stationary scores by face. `interior_approximation` constructs an interior point above any threshold strictly below a given cube score. `strict_threshold` gives the precise open-domain criterion, including equality at the optimum.
* `pruned_optimization` applies these facts to the tree factors, checking their positivity hypotheses and deriving the finite and strictly positive finite attainment criteria under arc coverage. The construction of algebraic representatives and bounds on their description length and the running time remain in the manuscript.

## Theorem 6. Feasibility gates

[GateDefs.lean](../lean/FixedTaxonLikelihood/GateDefs.lean) defines local message equations, repeated squaring over the binary digits of the counts and multiplication of the resulting powers. `gates_correct` proves that the gate outputs are exactly the likelihood. `gate_threshold` proves feasibility equivalence for any specified parameter domain. The manuscript counts variables, bounds coefficient lengths and gives the reduction to the existential theory of the reals.

## Proposition 7. Quartet examples

`face_value` computes the labeled pattern probability with identity pendant transitions. `face_optimum` proves uniqueness of the maximizing interior-edge attenuation including the boundary case. `uniform_optimum` shows that observing every labeled quartet pattern once gives a maximum exactly at uniformity, impossible for strictly positive attenuations. The proof sums over leaf states and uses the marginal law of the first cherry.

## Reproduction

~~~sh
python3 -B checks/verify.py
(cd lean && lake build && lake env lean scripts/Audit.lean)
python3 checks/comparator.py
~~~

The [target generator](../lean/scripts/sync_targets.py) derives the Challenge and Solution signatures, Comparator names and audit references from Main. Challenge contains intentional proof placeholders. The audit collects axioms of all library and Solution declarations including private helpers, allowing `propext`, `Classical.choice` and `Quot.sound`. It writes `lean/.lake/route_deps.tsv` for comparison with the [manuscript labels](paper_routes.tsv).

[verify.py](../checks/verify.py) compares direct state enumeration, sparse quartet polynomial evaluation and grouped pruning. It exercises arbitrary alphabet sizes, binary multiplicities, the threshold bound and the boundary examples using rational arithmetic. These tests are separate from the Lean proofs.
