# Formalization map

The [statement table](theorem-map.tsv) links the [paper](paper.pdf) to the [Challenge](../lean/palomar/IndependentSwitching/Challenge.lean) and [Solution](../lean/palomar/IndependentSwitching/Solution.lean). The [proof routes](paper_routes.tsv) list the numbered dependencies of each proof.

## Representation

* [Defs](../lean/IndependentSwitching/Defs.lean) defines a symmetric finite hidden Markov model with a uniform initial state. The expression `wordProbability` is the actual population probability of the specified word. Tuples of bits carry the independent switching matrix.
* [ReducedDefs](../lean/IndependentSwitching/ReducedDefs.lean) describes a fresh coordinate in product form and a uniform strict separation test. The persistent transition rates need only avoid one half.
* [ProfileDefs](../lean/IndependentSwitching/ProfileDefs.lean) encodes resolution lengths as natural numbers and their uniform averages as real polynomials. Calibration excludes equality of all conditional signal distributions between distinct profiles. The elimination matrix uses low rows for one anchor and a recurrence for the other.
* [ResolutionDefs](../lean/IndependentSwitching/ResolutionDefs.lean) describes ordinary and reticulated reductions, a deterministic choice rule, conditional distances for uniform binary resolutions, path mutation, and a finite product transition on indexed bits. A conditional distribution is compared by the expectations of all real test functions.
* [FamilyDefs](../lean/IndependentSwitching/FamilyDefs.lean) links an ordered history with named resolutions, an anchor, path marginals and landmark pairs. The model parameter includes the channel index, a mutation in the open source interval and a switch vector in the closed unit cube. The `familyModel` transition is the product of the named bit probabilities.
* [PersistentDefs](../lean/IndependentSwitching/PersistentDefs.lean) partitions the named coordinates at the half rate. [Persistent](../lean/IndependentSwitching/Persistent.lean) proves the reduction, nonsingularity and separation for the product chain on the remaining coordinates.
* [TripodDefs](../lean/IndependentSwitching/TripodDefs.lean) states an independent path-channel law from a uniform median and opposing integer distance shifts under a switch. [Tripod](../lean/IndependentSwitching/Tripod.lean) derives the centered triple identity and its strict failure on averaging.
* [LocalDefs](../lean/IndependentSwitching/LocalDefs.lean) gives distance data for a path gaining one or two edges and the possible peel profiles. [Local](../lean/IndependentSwitching/Local.lean) rules out matching the averaged scores with the integer powers of a pure model, allowing unequal mutation parameters.
* [QuartetDefs](../lean/IndependentSwitching/QuartetDefs.lean) specifies quartet path products, the crossing decomposition of a conditional row and the binary tripod probability. [Quartet](../lean/IndependentSwitching/Quartet.lean) proves the binary attachment identity, determinant averaging and strict quartet inequality.
* [WalshDefs](../lean/IndependentSwitching/WalshDefs.lean) defines the sign characters on a Boolean cube, their overlaps under a bijection, the averaged rows for a prescribed fresh subset and the rate equations. [Walsh](../lean/IndependentSwitching/Walsh.lean) proves orthogonality and the equivalence between transition transport and equality of bias products at nonzero overlaps.
* [Rates](../lean/IndependentSwitching/Rates.lean) proves the inverse sign and cost coordinates for persistent rates, classifies endpoint rates and converts product equality to parity and cost equations.
* [Collisions](../lean/IndependentSwitching/Collisions.lean) proves row matching, equality of laws by the overlap equations, existence by freezing the persistent coordinates and finiteness of the mutation candidates for distinct channels. [Locus](../lean/IndependentSwitching/Locus.lean) gives the parametrization at a fixed matching, independent of the remaining rates.

## Scope

The numbered results use these finite objects. For alphabets of size at least three, `tripod_identification` takes tripod laws for both fits and opposing paths for the rival. In the binary case `binary_identification` requires quartet products on the pure fit. Its rival with a half rate must have both integer profiles or a conditional row with a crossing. The [paper](paper.tex) derives these inputs from the directed graph. It treats graph reduction, marginalization, placement of the witnesses, replacement of local attachments and selection of the interior branch. Lean verifies the conditional probability calculations and the implications of the stated inputs. The rate classification needs the channel and landmark hypotheses. The computational root tests, enumeration of the collision systems and the [finite certificate through six leaves](../checks/verify_six.py) are independent of Lean. See the [verification record](../checks/VERIFICATION.md) for the source conventions and test design.

## Correspondence

| Paper label | Target | Proof module | Content |
|---|---|---|---|
| `lem:span` | `feature_span_top` | [Spanning](../lean/IndependentSwitching/Spanning.lean) | The word features span the hidden coordinate space. |
| `lem:moments` | `sameWordLaw_moments` | [Words](../lean/IndependentSwitching/Words.lean) | Equality of word laws implies equality of observable bilinear forms. |
| `thm:hmm` | `hmm_identifiable` | [Identifiability](../lean/IndependentSwitching/Identifiability.lean) | Separation and nonsingularity imply hidden state identification. |
| `thm:hmm` | `state_count_identifiable` | [Identifiability](../lean/IndependentSwitching/Identifiability.lean) | The observed law determines the state count in this class. |
| `thm:hmm` | `finite_word_witness` | [Identifiability](../lean/IndependentSwitching/Identifiability.lean) | A finite word separates nonisomorphic models in this class. |
| `thm:block` | `block_law` | [Cutoff](../lean/IndependentSwitching/Cutoff.lean) | A single block length decides equality of all word laws. |
| `thm:block` | `block_identification` | [Cutoff](../lean/IndependentSwitching/Cutoff.lean) | A block with the stated length identifies a separated nonsingular model. |
| `thm:minimal` | `minimal_order` | [Minimal](../lean/IndependentSwitching/Minimal.lean) | Such a model realizes the smallest possible order among symmetric representations. |
| `thm:minimal` | `bounded_competitor` | [Minimal](../lean/IndependentSwitching/Minimal.lean) | Every competitor of at most that order is identified by a finite block. |
| `thm:kernel` | `inverseSwitchingKernel_mul` | [Kernel](../lean/IndependentSwitching/Kernel.lean) | The product of the bit inverses is a left inverse. |
| `thm:kernel` | `switchingKernel_injective_iff` | [Kernel](../lean/IndependentSwitching/Kernel.lean) | The switch kernel is injective precisely when all rates differ from one half. |
| `thm:kernel` | `independent_switching_identifiable` | [Kernel](../lean/IndependentSwitching/Kernel.lean) | The nonhalf model determines the dimension, emissions and switching matrix up to relabelling. |
| `thm:lumping` | `fresh_coordinate_lumping` | [Lumping](../lean/IndependentSwitching/Lumping.lean) | Averaging over uniform fresh coordinates preserves every word probability. |
| `thm:lumping` | `quotient_law` | [Quotient](../lean/IndependentSwitching/Quotient.lean) | The reduced kernel and averaged emissions classify the observable laws under the test hypothesis. |
| `thm:binary` | `binary_fair_fibre` | [Lumping](../lean/IndependentSwitching/Lumping.lean) | The sum of the emission probabilities determines the binary fair-switch law. |
| `thm:binary` | `binary_fibre_interval` | [Lumping](../lean/IndependentSwitching/Lumping.lean) | The binary fibre at fixed sum is an explicit interval. |
| `ex:binary` | `fair_examples_same_word_law` | [Lumping](../lean/IndependentSwitching/Lumping.lean) | The binary example models have identical word laws. |
| `ex:binary` | `fair_examples_separated` | [Lumping](../lean/IndependentSwitching/Lumping.lean) | Each example has distinct emissions. |
| `ex:binary` | `fair_examples_not_emission_isomorphic` | [Lumping](../lean/IndependentSwitching/Lumping.lean) | No state permutation matches the example emissions. |
| `lem:signal` | `pair_law_contrast` | [Mutation](../lean/IndependentSwitching/Mutation.lean) | A diagonal entry of a pair marginal gives a path generating function. |
| `lem:ordered` | `ordered_history_unique` | [Histories](../lean/IndependentSwitching/Histories.lean) | The generating functions at one half and two determine the reduction history. |
| `lem:calibrate` | `unknown_fidelity` | [Calibration](../lean/IndependentSwitching/Calibration.lean) | The resolution laws of pair fidelities identify the mutation fidelity and history. |
| `lem:eliminate` | `power_solution` | [Elimination](../lean/IndependentSwitching/Elimination.lean) | Matching cross equations force a zero of the elimination determinant. |
| `lem:eliminate` | `nonconstant_elimination` | [Elimination](../lean/IndependentSwitching/Elimination.lean) | A match with a variable cross distance certifies a nonzero determinant polynomial. |
| `thm:exceptions` | `exception_certificate` | [Exceptional](../lean/IndependentSwitching/Exceptional.lean) | A rational polynomial certificate covers every cross match under calibration. |
| `thm:exceptions` | `algebraic_exceptions` | [Exceptional](../lean/IndependentSwitching/Exceptional.lean) | The projected collision set is finite and algebraic. |
| `thm:joint` | `joint_mutation` | [Profiles](../lean/IndependentSwitching/Profiles.lean) | Diagonals of pair marginals jointly identify mutation and bounded histories off a finite algebraic set. |
| `lem:rates` | `landmark_rates` | [Landmarks](../lean/IndependentSwitching/Landmarks.lean) | Adjacent site laws recover the rates at labelled landmarks. |
| `thm:fibre` | `fixed_fibre` | [Fibre](../lean/IndependentSwitching/Fibre.lean) | Each supplied channel supports at most one parameter choice per adjacent law. |
| `thm:fibre` | `finite_fibre` | [Fibre](../lean/IndependentSwitching/Fibre.lean) | A finite family of channels has finite observational fibres. |
| `thm:fibre` | `generic_parameters` | [Fibre](../lean/IndependentSwitching/Fibre.lean) | Outside the exceptional set the adjacent law identifies the channel and all parameters. |
| `thm:family` | `family_block_law` | [Cube](../lean/IndependentSwitching/Cube.lean) | The stated finite block decides equality of the full laws for arbitrary rates. |
| `thm:family` | `family_identification` | [Cube](../lean/IndependentSwitching/Cube.lean) | A nonhalf model is identified against every nonhalf competitor and every competitor of at most its order. |
| `thm:persistent` | `persistent_model` | [Persistent](../lean/IndependentSwitching/Persistent.lean) | Averaging all half-rate coordinates gives a separated nonsingular realization. |
| `thm:persistent` | `persistent_equivalence` | [Persistent](../lean/IndependentSwitching/Persistent.lean) | A block determines the persistent count, transition and conditional rows up to relabelling. |
| `thm:persistent` | `pure_comparison` | [Persistent](../lean/IndependentSwitching/Persistent.lean) | The persistent orders give a sufficient block bound for comparison. |
| `lem:tripod` | `tripod_identity` | [Tripod](../lean/IndependentSwitching/Tripod.lean) | The squared centered triple moment factors into the pair scores. |
| `lem:tripod` | `fresh_tripod` | [Tripod](../lean/IndependentSwitching/Tripod.lean) | A fresh coordinate gives a strict triple inequality in each conditional row. |
| `thm:tripod` | `tripod_identification` | [Tripod](../lean/IndependentSwitching/Tripod.lean) | On at least three letters no half-rate competitor can mimic a nonhalf fit. |
| `lem:local` | `local_obstruction` | [Local](../lean/IndependentSwitching/Local.lean) | A short swing and a local peel prevent every matching with pure rows. |
| `lem:quartet` | `quartet_identity` | [Quartet](../lean/IndependentSwitching/Quartet.lean) | The binary four-leaf moment is the sum of a pair product and an absolute difference. |
| `lem:quartet` | `crossing_quartet` | [Quartet](../lean/IndependentSwitching/Quartet.lean) | A crossing gives a strict four-leaf inequality. |
| `lem:collapse` | `spin_collapse` | [Quartet](../lean/IndependentSwitching/Quartet.lean) | Averaging a short binary attachment gives a single positive tripod. |
| `thm:binaryfamily` | `binary_identification` | [Quartet](../lean/IndependentSwitching/Quartet.lean) | The binary local and crossing alternatives exclude a half-rate competitor. |
| `lem:walsh` | `walsh_orthogonal` | [Walsh](../lean/IndependentSwitching/Walsh.lean) | Boolean characters are orthogonal for the counting measure. |
| `lem:walsh` | `walsh_eigenvalue` | [Walsh](../lean/IndependentSwitching/Walsh.lean) | Each character has eigenvalue equal to the selected product of biases. |
| `thm:walsh` | `walsh_equivalence` | [Walsh](../lean/IndependentSwitching/Walsh.lean) | The overlap test is equivalent to equality of the transported transition matrices. |
| `lem:cost` | `rate_coordinate` | [Rates](../lean/IndependentSwitching/Rates.lean) | A nonhalf switch is recovered from its sign and cost. The cost vanishes at the endpoints. |
| `lem:cost` | `cost_coordinate` | [Rates](../lean/IndependentSwitching/Rates.lean) | Every sign and nonnegative cost gives a unique admissible nonhalf coordinate. |
| `lem:cost` | `signed_product` | [Rates](../lean/IndependentSwitching/Rates.lean) | The selected bias product factors into a parity sign and an exponential. |
| `thm:equations` | `rate_equations` | [Rates](../lean/IndependentSwitching/Rates.lean) | Equality of transported persistent kernels is given by parity and cost equations. |
| `lem:match` | `row_matching` | [Collisions](../lean/IndependentSwitching/Collisions.lean) | The fresh subsets determine the row sets and matching is unique when they coincide. |
| `thm:collision` | `collision_test` | [Collisions](../lean/IndependentSwitching/Collisions.lean) | A row match and its parity and cost equations classify equality of all word laws. |
| `thm:frozen` | `frozen_equivalence` | [Collisions](../lean/IndependentSwitching/Collisions.lean) | Matching row sets suffice by freezing every persistent bit in both channels. |
| `thm:frozen` | `collision_exists` | [Collisions](../lean/IndependentSwitching/Collisions.lean) | Row sets decide existence of any rate collision with prescribed fresh subsets. |
| `thm:locus` | `prescribed_matching` | [Locus](../lean/IndependentSwitching/Locus.lean) | For fixed fresh subsets the matching bijection is independent of the other rates. |
| `thm:locus` | `prescribed_rates` | [Locus](../lean/IndependentSwitching/Locus.lean) | Nonnegative costs and signs give a unique rate vector with the prescribed fresh subset. |
| `thm:locus` | `rate_data_exists` | [Locus](../lean/IndependentSwitching/Locus.lean) | Every admissible rate vector admits sign and cost data at its fresh subset. |
| `thm:locus` | `collision_locus` | [Locus](../lean/IndependentSwitching/Locus.lean) | A fixed matching yields a parity system and a homogeneous real linear system for the entire locus. |
| `thm:candidates` | `collision_candidates` | [Collisions](../lean/IndependentSwitching/Collisions.lean) | Distinct fits with equal laws require different channels and exceptional fidelities on both sides. |
| `thm:candidates` | `matched_candidates` | [Collisions](../lean/IndependentSwitching/Collisions.lean) | Masked-row coincidences across distinct channels have only finitely many possible fidelity pairs. |
