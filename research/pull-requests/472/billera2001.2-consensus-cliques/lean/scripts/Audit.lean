/-! Prepared axiom-inspection commands. Run only after a successful library build.
Not executed during source-review preparation. -/
import ConsensusCliques.Basic
import ConsensusCliques.Spider
import ConsensusCliques.Geometry
import ConsensusCliques.Robust
import ConsensusCliques.Recognition
import ConsensusCliques.Pages

#print axioms ConsensusCliques.spider_expansion
#print axioms ConsensusCliques.spider_origin
#print axioms ConsensusCliques.spider_nonpositive_min
#print axioms ConsensusCliques.spider_positive_gap
#print axioms ConsensusCliques.spider_positive_unique
#print axioms ConsensusCliques.retraction_improves
#print axioms ConsensusCliques.page_energy_lower
#print axioms ConsensusCliques.page_origin_optimal
#print axioms ConsensusCliques.page_radial_exact_gap
#print axioms ConsensusCliques.page_positive_improvement
#print axioms ConsensusCliques.two_pages_cannot_win
#print axioms ConsensusCliques.page_margin_stable
