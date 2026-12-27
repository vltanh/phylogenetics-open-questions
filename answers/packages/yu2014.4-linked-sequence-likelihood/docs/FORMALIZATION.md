# Proof map

The [paper](paper.pdf) and the [Lean definitions](../lean/SequenceML/Common.lean) use the same population clocks, JC69 increments and first-event recursions. The [Challenge](../lean/palomar/SequenceML/Challenge.lean) imports the definitions. Each [Solution](../lean/palomar/SequenceML/Solution.lean) target in `SequenceML` applies the corresponding declaration of `SequenceML.Proof`. See the [theorem table](theorem-map.tsv), [proof references](paper_routes.tsv) and [verification commands](../VERIFICATION.md).

| Paper label | Module | Target | Mathematical statement |
| --- | --- | --- | --- |
| `thm:sites` | [Transform](../lean/SequenceML/Transform.lean) | `shared_trace` | The conditional likelihood multiplies the site probabilities on one realized genealogy. |
| `lem:transfer` | [Character](../lean/SequenceML/Character.lean) | `strand_transfer` | A linked strand character is an eigenfunction for the substitution step. |
| `thm:fourier` | [Transform](../lean/SequenceML/Transform.lean) | `trace_likelihood` | All linked sites use the same trace, with one expansion in its joint attenuations. |
| `lem:merge` | [Merges](../lean/SequenceML/Merges.lean) | `merger_bound` | There is one option per unordered pair. Each coalescence reduces length and cannot increase total degree. |
| `lem:fuel` | [Depth](../lean/SequenceML/Depth.lean) | `full_integrals` | Recursion past the maximum number of mergers leaves the finite-edge and ancestral integrals unchanged. |
| `lem:strict` | [Merges](../lean/SequenceML/Merges.lean) | `hazard_drop` | The combined coalescence and mutation exponent drops strictly after each merger. |
| `lem:survive` | [Merges](../lean/SequenceML/Merges.lean) | `segment_weight` | Survival times the joint moment gives the combined attenuation. |
| `lem:integral` | [Convolution](../lean/SequenceML/Convolution.lean) | `integrate_power` | Analytic integration of an exponential continuation over the first merger time. |
| `lem:lift` | [Convolution](../lean/SequenceML/Convolution.lean) | `integrate_spectrum` | A finite polynomial continuation passes through the first-event integral term by term. |
| `lem:span` | [Merges](../lean/SequenceML/Merges.lean) | `spectrum_bound` | All powers at a forest are bounded by its combined exponent. |
| `thm:edge` | [Integrate](../lean/SequenceML/Integrate.lean) | `edge_transfer` | A finite coalescent edge integrates the linked-site expansion into a bounded spectrum. |
| `thm:root` | [Root](../lean/SequenceML/Root.lean) | `root_transfer` | Above the species root the entire waiting time is integrated with a rational factor at each merger. |
| `ex:linkage` | [Example](../lean/SequenceML/Example.lean) | `linkage` | Using independent genealogies for the sites changes the likelihood of a constant alignment. |
| `lem:encode` | [Traverse](../lean/SequenceML/Traverse.lean) | `settings` | Positive transformed lengths at most one give nonnegative times and the assigned variables. |
| `lem:route` | [Traverse](../lean/SequenceML/Traverse.lean) | `route_transfer` | Independent parental choices for arriving lineages preserve the trace expansion. |
| `lem:send` | [Traverse](../lean/SequenceML/Traverse.lean) | `send_transfer` | One population edge maps a continuation to a polynomial in its length variable. |
| `lem:vertex` | [Traverse](../lean/SequenceML/Traverse.lean) | `vertex_transfer` | Backward traversal uses the same continuation for all arrivals in a parent population. |
| `thm:locus` | [Traverse](../lean/SequenceML/Traverse.lean) | `alignment_polynomial` | The network integral on a whole alignment equals a rational polynomial evaluated at encoded parameters. |
| `thm:joint` | [Traverse](../lean/SequenceML/Traverse.lean) | `sequence_ml` | The direct likelihood for independent loci is polynomial on transformed parameters. |
| `thm:mass` | [Mass](../lean/SequenceML/Mass.lean) | `normalization` | For any encoded instance the integrated alignment probabilities have total mass one. |
| `thm:law` | [Positive](../lean/SequenceML/Positive.lean) | `network_law` | Every admissible population network induces a probability distribution on whole alignments. |
| `lem:columns` | [Columns](../lean/SequenceML/Columns.lean) | `column_product` | Multiplication of single-site polynomials groups joint amplitudes by total clade degrees. |
| `thm:count` | [Size](../lean/SequenceML/Size.lean) | `profile_bound` | Complement symmetry bounds the surviving profiles polynomially in locus length for fixed sample size. |
| `lem:response` | [Scale](../lean/SequenceML/Scale.lean) | `mode_response` | The unit response depends only on the profile of the strand frequencies. |
| `thm:compile` | [Compress](../lean/SequenceML/Compress.lean) | `compress` | Using one response per surviving site profile gives the same polynomial as the full locus transform. |
| `lem:clock` | [Grid](../lean/SequenceML/Grid.lean) | `ranked_clock` | With a common multiple of the clock denominators, each transformed edge duration is the product of the shared gap variables repeated by the appropriate factors. |
| `lem:substitution` | [Variation](../lean/SequenceML/Variation.lean) | `substitution` | Rationally scaled products implement parameter sharing and positive inputs stay admissible. |
| `thm:score` | [Variation](../lean/SequenceML/Variation.lean) | `program_score` | The compressed program scores a complete network and multilocus data on its admissible domain. |
| `thm:box` | [Variation](../lean/SequenceML/Variation.lean) | `box_bound` | A polynomial box has rational upper bound on rational endpoints and shrinks at a computable rate. |
| `lem:certificate` | [Certificate](../lean/SequenceML/Certificate.lean) | `upper_certificate` | A nonnegative expansion of the slack in coordinates and complements bounds the score. |
| `thm:closed` | [Variation](../lean/SequenceML/Variation.lean) | `closed_maximum` | The continuous extension attains a maximum on the closed cube. |
| `thm:grid` | [Grid](../lean/SequenceML/Grid.lean) | `global_fit` | A rational grid maximizer is admissible and controls the likelihood over every topology and closed parameter cube. |
| `cor:fit` | [Grid](../lean/SequenceML/Grid.lean) | `fit_to_tolerance` | For every tolerance there is an admissible parameterized network within that tolerance of the global supremum. |
| `lem:hybrid` | [Trio](../lean/SequenceML/Trio.lean) | `trio_mixture` | The hybrid-tip network with one arriving lineage mixes the two full alignment likelihoods. |
| `thm:paired` | [Trio](../lean/SequenceML/Trio.lean) | `paired_fit` | Swapped and unequal endpoint likelihoods identify the shared inheritance fraction by an exact likelihood gap. |

The exponential integral identities allow arbitrary real durations by orientation of finite integrals. Their probabilistic interpretation uses nonnegative times and admissible probabilities. `Network` enforces increasing, distinct parents. The biological use assigns the sampled tips to vertices. `Candidate` specifies the alignment collection and induced parameters. Inference compares candidates on the same data. `global_fit` includes limits at infinite durations in the polynomial comparison, while its selected point has finite durations.

The [exact examples](REPORT.md) distinguish conditional theorems from independently computed numerical data. The Lean definition `compressed` uses a representative of a supported profile. The executable algorithm evaluates the recurrence from the profile itself, using `mode_response` for independence from the representative.
