module

public meta import Lean.Elab.Command
import all CorpetCycle.Defs
import all CorpetCycle.Bounds
import all CorpetCycle.Maximum
import all CorpetCycle.Clustering
import all CorpetCycle.Certificates
import all CorpetCycle.Main
import all CorpetCycle.Uniform
import all CorpetCycle.Solution

/-! Future kernel axiom report; not executed for this source-reviewed draft. -/

#print axioms CorpetCycle.dominance_sound
#print axioms CorpetCycle.parameters_positive
#print axioms CorpetCycle.merge_certificates
#print axioms CorpetCycle.initial_certificates
#print axioms CorpetCycle.guide_certificates
#print axioms CorpetCycle.reconstructed_alignments
#print axioms CorpetCycle.center_certificate_values
#print axioms CorpetCycle.robust_alignments
#print axioms CorpetCycle.robust_initialization
#print axioms CorpetCycle.robust_cycle
#print axioms CorpetCycle.orbit_alternates
#print axioms CorpetCycle.not_eventually_constant
#print axioms CorpetCycle.no_strict_potential
#print axioms CorpetCycle.no_strict_decreasing_potential
#print axioms CorpetCycle.center_score_drop
#print axioms CorpetCycle.boundary_tie
#print axioms CorpetCycle.Uniform.exact_certificates
#print axioms CorpetCycle.Uniform.exact_initial_certificates
#print axioms CorpetCycle.Uniform.uniform_guide_strict
#print axioms CorpetCycle.Uniform.uniform_cycle
#print axioms CorpetCycle.Uniform.uniform_scores
