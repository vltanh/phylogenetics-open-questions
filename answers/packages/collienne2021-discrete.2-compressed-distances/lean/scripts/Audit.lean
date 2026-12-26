import CompressedDCT.Defs
import CompressedDCT.Core
import CompressedDCT.Topology
import CompressedDCT.GapPaths
import CompressedDCT.Runs
import CompressedDCT.SourceBridge
import CompressedDCT.Assembly
import CompressedDCT.Validity
import CompressedDCT.Suffix

/-! Target axiom queries; enforcing full audits are in FullAudit.lean and FullSolutionAudit.lean. -/

#print axioms CompressedDCT.clear_raised
#print axioms CompressedDCT.sweep_raised
#print axioms CompressedDCT.raised_eq_self
#print axioms CompressedDCT.raised_monotone
#print axioms CompressedDCT.raised_clock_valid
#print axioms CompressedDCT.occupied_prefix
#print axioms CompressedDCT.clear_mass
#print axioms CompressedDCT.sweep_mass
#print axioms CompressedDCT.raised_cost
#print axioms CompressedDCT.raised_height_bound
#print axioms CompressedDCT.clock_gives_timed
#print axioms CompressedDCT.update_between
#print axioms CompressedDCT.length_block_up
#print axioms CompressedDCT.clock_path_reverse
#print axioms CompressedDCT.length_block_down
#print axioms CompressedDCT.two_representatives
#print axioms CompressedDCT.crossing_bound
#print axioms CompressedDCT.descent_length_bound
#print axioms CompressedDCT.phase_block_bound
#print axioms CompressedDCT.total_block_bound
#print axioms CompressedDCT.leaves_mapRanks
#print axioms CompressedDCT.lca_mapRanks
#print axioms CompressedDCT.rank_crossing_lca
#print axioms CompressedDCT.nni_bags
#print axioms CompressedDCT.nni_unique
#print axioms CompressedDCT.nni_ranked
#print axioms CompressedDCT.nni_crossing_lca
#print axioms CompressedDCT.nni_preserves_lower_subtree
#print axioms CompressedDCT.subtree_mapRanks
#print axioms CompressedDCT.mapRanks_fixed
#print axioms CompressedDCT.rank_preserves_lower_subtree
#print axioms CompressedDCT.leaves_forkWith
#print axioms CompressedDCT.ranks_forkWith
#print axioms CompressedDCT.rankBag_forkWith
#print axioms CompressedDCT.leafBag_forkWith
#print axioms CompressedDCT.lca_comm
#print axioms CompressedDCT.nni_oriented_lca
#print axioms CompressedDCT.nni_oriented_pair_lca
#print axioms CompressedDCT.clock_path_append
#print axioms CompressedDCT.suffix_clock_valid
#print axioms CompressedDCT.suffix_block
#print axioms CompressedDCT.suffix_path
#print axioms CompressedDCT.gap_compression
#print axioms CompressedDCT.clock_path_timed_end
#print axioms CompressedDCT.leaves_plug
#print axioms CompressedDCT.lca_plug
#print axioms CompressedDCT.crossing_actual
#print axioms CompressedDCT.crossing_run_count
#print axioms CompressedDCT.actual_crossing_bound
#print axioms CompressedDCT.pull_event_cost
#print axioms CompressedDCT.actual_phase_block_bound
#print axioms CompressedDCT.clock_spacing
#print axioms CompressedDCT.source_push_eq
#print axioms CompressedDCT.clock_baseline
#print axioms CompressedDCT.target_room
#print axioms CompressedDCT.sweep_on_domain
#print axioms CompressedDCT.down_steps_closed
#print axioms CompressedDCT.general_gap_cost
#print axioms CompressedDCT.compile_event
#print axioms CompressedDCT.compiled_script_exact
#print axioms CompressedDCT.compiled_distance_transfer
#print axioms CompressedDCT.ranks_mapRanks
#print axioms CompressedDCT.bags_mapRanks
#print axioms CompressedDCT.unique_mapRanks
#print axioms CompressedDCT.ranked_subtree
#print axioms CompressedDCT.ranks_below_root
#print axioms CompressedDCT.ranked_mapRanks
#print axioms CompressedDCT.swap_bound
#print axioms CompressedDCT.swap_strict
#print axioms CompressedDCT.rank_swap_ranked
#print axioms CompressedDCT.no_child_rank_certificate
#print axioms CompressedDCT.rank_swap_dct_valid
#print axioms CompressedDCT.rank_swap_event
#print axioms CompressedDCT.mem_rankBag
#print axioms CompressedDCT.unique_children
#print axioms CompressedDCT.nni_rank_absent
#print axioms CompressedDCT.nni_ranks
#print axioms CompressedDCT.ranks_plug_congr
#print axioms CompressedDCT.bags_plug_congr
#print axioms CompressedDCT.ranked_plug_inner
#print axioms CompressedDCT.unique_plug_inner
#print axioms CompressedDCT.ranked_plug_replace
#print axioms CompressedDCT.nni_context_dct_valid
#print axioms CompressedDCT.ranks_subset_plug
#print axioms CompressedDCT.nni_context_preserves_lower_subtree
#print axioms CompressedDCT.lca_rank_mem
#print axioms CompressedDCT.ranked_rank_bound
#print axioms CompressedDCT.ranked_fork_swap
#print axioms CompressedDCT.ranked_forkWith_iff
#print axioms CompressedDCT.nni_oriented_ranked
#print axioms CompressedDCT.nni_oriented_bags
#print axioms CompressedDCT.nni_oriented_ranks
#print axioms CompressedDCT.nni_oriented_context_dct_valid
#print axioms CompressedDCT.lower_subtree_fork_iff
#print axioms CompressedDCT.lower_subtree_forkWith_iff
#print axioms CompressedDCT.nni_oriented_preserves_lower_subtree
#print axioms CompressedDCT.nni_oriented_context_preserves_lower_subtree
#print axioms CompressedDCT.crossing_preserves_dct_valid
#print axioms CompressedDCT.tail_clock_valid
#print axioms CompressedDCT.suffix_baseline
#print axioms CompressedDCT.offset_raised_ge
#print axioms CompressedDCT.offset_raised_prefix
#print axioms CompressedDCT.offset_raised_clock_valid
#print axioms CompressedDCT.splice_cost
#print axioms CompressedDCT.offset_raised_path
#print axioms CompressedDCT.suffix_gap_compression
#print axioms CompressedDCT.offset_raised_height
#print axioms CompressedDCT.clock_path_dct_valid
#print axioms CompressedDCT.lower_clock_valid
#print axioms CompressedDCT.lower_clock_path
#print axioms CompressedDCT.predecessor_pull
