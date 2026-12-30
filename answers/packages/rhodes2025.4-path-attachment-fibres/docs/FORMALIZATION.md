# From the paper to Lean

[Paper](paper.pdf) · [Model](../COVERAGE.md) · [Challenge](../lean/palomar/PathAttachment/Challenge.lean) · [Solution](../lean/palomar/PathAttachment/Solution.lean)

Lean proves routing, degree balance, the ladder, distance inversion, feasibility and optimality, joint recovery from left-of-knot probabilities, both reticulation spectra and error bounds. The manuscript gives the caterpillar interpretation of route distances and split events. The run extraction algorithm and statistical interpretation are outside the formal statements.

The public name in Challenge and Solution has the prefix `PathAttachmentChallenge.`. Each proof applies the same-named theorem under `PathAttachment.` from the module linked below. The [proof references](paper_routes.tsv) are checked against dependencies produced by [the audit](../lean/scripts/Audit.lean).

| Paper | Theorem | Proof module |
| --- | --- | --- |
| Routing reduction (`prop:routing`) | `atom_physical_distance` | [Fibres](../lean/PathAttachment/Fibres.lean) |
| Routing reduction (`prop:routing`) | `physicalAtom_spec` | [Physical](../lean/PathAttachment/Physical.lean) |
| Routing reduction (`prop:routing`) | `dag_attachment_law` | [Routing](../lean/PathAttachment/Routing.lean) |
| Routing reduction (`prop:routing`) | `dag_route_mean_pos` | [Routing](../lean/PathAttachment/Routing.lean) |
| Routing reduction (`prop:routing`) | `dag_route_source_bound` | [Routing](../lean/PathAttachment/Routing.lean) |
| Complete fibre coordinates (`thm:fibre`) | `same_profile_iff` | [Fibres](../lean/PathAttachment/Fibres.lean) |
| Complete fibre coordinates (`thm:fibre`) | `recover_decode` | [Decoder](../lean/PathAttachment/Decoder.lean) |
| Complete fibre coordinates (`thm:fibre`) | `reconstruct_profile` | [Decoder](../lean/PathAttachment/Decoder.lean) |
| Feasibility and minimum sites (`thm:sites`) | `raw_profile_realization` | [Feasibility](../lean/PathAttachment/Feasibility.lean) |
| Feasibility and minimum sites (`thm:sites`) | `raw_profile_necessity` | [Feasibility](../lean/PathAttachment/Feasibility.lean) |
| Feasibility and minimum sites (`thm:sites`) | `run_minimum_sites` | [Runs](../lean/PathAttachment/Runs.lean) |
| Feasibility and minimum sites (`thm:sites`) | `singleton_run_obstruction` | [Runs](../lean/PathAttachment/Runs.lean) |
| Feasibility and minimum sites (`thm:sites`) | `cover_sites_injective` | [Feasibility](../lean/PathAttachment/Feasibility.lean) |
| Feasibility and minimum sites (`thm:sites`) | `uniform_minimum_sites` | [Dense](../lean/PathAttachment/Dense.lean) |
| Feasibility and minimum sites (`thm:sites`) | `arbitrarily_large_site_minimum` | [Dense](../lean/PathAttachment/Dense.lean) |
| Degree balance and realization (`prop:graph`) | `binary_degree_count` | [NetworkCount](../lean/PathAttachment/NetworkCount.lean) |
| Degree balance and realization (`prop:graph`) | `one_sink_reticulation_count` | [NetworkCount](../lean/PathAttachment/NetworkCount.lean) |
| Degree balance and realization (`prop:graph`) | `ladder_binary_degrees` | [NetworkCount](../lean/PathAttachment/NetworkCount.lean) |
| Degree balance and realization (`prop:graph`) | `graph_reticulation_lower_for_route` | [Routing](../lean/PathAttachment/Routing.lean) |
| Degree balance and realization (`prop:graph`) | `weighted_ladder_realization` | [LadderRouting](../lean/PathAttachment/LadderRouting.lean) |
| Degree balance and realization (`prop:graph`) | `weighted_ladder_constant_length` | [LadderRouting](../lean/PathAttachment/LadderRouting.lean) |
| Degree balance and realization (`prop:graph`) | `atom_ladder_realizes` | [AtomLadder](../lean/PathAttachment/AtomLadder.lean) |
| Degree balance and realization (`prop:graph`) | `joint_ladder_realizes` | [AtomLadder](../lean/PathAttachment/AtomLadder.lean) |
| Exact reticulation spectrum (`thm:spectrum`) | `refined_mass` | [Splitting](../lean/PathAttachment/Splitting.lean) |
| Exact reticulation spectrum (`thm:spectrum`) | `refined_card` | [Splitting](../lean/PathAttachment/Splitting.lean) |
| Exact reticulation spectrum (`thm:spectrum`) | `refined_sites_injective` | [Splitting](../lean/PathAttachment/Splitting.lean) |
| Exact reticulation spectrum (`thm:spectrum`) | `refined_same_profile` | [Splitting](../lean/PathAttachment/Splitting.lean) |
| Exact reticulation spectrum (`thm:spectrum`) | `network_profile_necessary_conditions` | [NetworkLink](../lean/PathAttachment/NetworkLink.lean) |
| Exact reticulation spectrum (`thm:spectrum`) | `network_reticulation_minimum_lower` | [NetworkLink](../lean/PathAttachment/NetworkLink.lean) |
| Exact reticulation spectrum (`thm:spectrum`) | `refined_optimal_law` | [Spectrum](../lean/PathAttachment/Spectrum.lean) |
| Exact reticulation spectrum (`thm:spectrum`) | `network_feasibility_iff` | [Spectrum](../lean/PathAttachment/Spectrum.lean) |
| Exact reticulation spectrum (`thm:spectrum`) | `network_witness_minimum_lower` | [Spectrum](../lean/PathAttachment/Spectrum.lean) |
| Exact reticulation spectrum (`thm:spectrum`) | `network_reticulation_spectrum` | [Spectrum](../lean/PathAttachment/Spectrum.lean) |
| Joint fibre (`thm:joint`) | `gap_inverse` | [Joint](../lean/PathAttachment/Joint.lean) |
| Joint fibre (`thm:joint`) | `joint_fibre` | [Joint](../lean/PathAttachment/Joint.lean) |
| Joint feasibility and spectrum (`thm:joint-spectrum`) | `joint_necessary` | [Joint](../lean/PathAttachment/Joint.lean) |
| Joint feasibility and spectrum (`thm:joint-spectrum`) | `gap_reconstruct` | [Joint](../lean/PathAttachment/Joint.lean) |
| Joint feasibility and spectrum (`thm:joint-spectrum`) | `refined_quartet` | [Joint](../lean/PathAttachment/Joint.lean) |
| Joint feasibility and spectrum (`thm:joint-spectrum`) | `joint_spectrum` | [Joint](../lean/PathAttachment/Joint.lean) |
| Deterministic error bounds (`thm:error`) | `gap_stability` | [Joint](../lean/PathAttachment/Joint.lean) |
| Deterministic error bounds (`thm:error`) | `gap_selection` | [Joint](../lean/PathAttachment/Joint.lean) |

A finite atom law and a graph witness have different roles. `NetworkWitness` requires the actual degrees and source positions and the observation of the recursively evaluated sink. For the joint spectrum `JointRealizes` tests the cumulative probability at each supplied knot on that same network. In particular, the inverse has to produce a ranked graph even if the raw vectors do not come with any realizing law.
