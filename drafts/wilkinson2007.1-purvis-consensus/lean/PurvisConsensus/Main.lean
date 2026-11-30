import PurvisConsensus.Certificate
import PurvisConsensus.Minimum

namespace PurvisConsensus

/-- The gap and exact optimizer hold for arbitrary retained-fork presentations,
so child ordering and contracted multifurcations do not alter the result. -/
theorem exact_optimizer (t : Tree) (ht : Candidate t) :
    17 ≤ score (clusters t) ∧ (score (clusters t) = 17 ↔ clusters t = target) := by
  rcases table_gap (clusters t) (candidate_covered t ht) with h | h
  · rw [h,target_score]
    simp
  · constructor
    · omega
    · constructor
      · intro heq
        omega
      · intro heq
        rw [heq,target_score] at h
        omega

theorem strict_gap (t : Tree) (ht : Candidate t) (hne : clusters t ≠ target) :
    18 ≤ score (clusters t) := by
  rcases table_gap (clusters t) (candidate_covered t ht) with h | h
  · exact (hne h).elim
  · exact h

/-- The strict consensus of the entire optimum set is exactly the unique hierarchy. -/
theorem strict_consensus_exact (A : Mask) : CommonOptimalClade A ↔ A ∈ target := by
  constructor
  · intro h
    have hw : score (clusters witness) = 17 := by
      rw [concrete_clusters.2.2.2.1,target_score]
    have hm := h witness concrete_candidates.2.2.2.1 hw
    rwa [concrete_clusters.2.2.2.1] at hm
  · intro hm t ht hs
    rw [(exact_optimizer t ht).2.mp hs]
    exact hm

/-- One profile proves the three co-Pareto failures and both sub-Pareto failures.
The opposing unanimous relations are explicit, not merely omitted in the result. -/
theorem five_failures :
    Candidate inputA ∧ Candidate inputB ∧ Candidate inputC ∧ Candidate witness ∧
    CommonOptimalClade 22 ∧ (22 : Mask) ∉ clusters inputA ∧
    (22 : Mask) ∉ clusters inputB ∧ (22 : Mask) ∉ clusters inputC ∧
    StarDisplays 1 2 0 ∧
    ¬ Displays (clusters inputA) 1 2 0 ∧ ¬ Displays (clusters inputB) 1 2 0 ∧
    ¬ Displays (clusters inputC) 1 2 0 ∧
    Displays (clusters inputA) 0 1 2 ∧ Displays (clusters inputB) 0 1 2 ∧
    Displays (clusters inputC) 0 1 2 ∧
    Nests target 6 1 ∧ ¬ Nests (clusters inputA) 6 1 ∧
    ¬ Nests (clusters inputB) 6 1 ∧ ¬ Nests (clusters inputC) 6 1 ∧
    Nests (clusters inputA) 3 4 ∧ Nests (clusters inputB) 3 4 ∧
    Nests (clusters inputC) 3 4 := by
  rcases concrete_relationships with ⟨ha,hb,hc,_,_,hna,hnb,hnc⟩
  rcases concrete_nestings with ⟨na,nb,nc,nt,_,nna,nnb,nnc⟩
  rcases concrete_components with ⟨ct,ca,cb,cc⟩
  have common : CommonOptimalClade 22 := (strict_consensus_exact 22).mpr ct
  have star : StarDisplays 1 2 0 :=
    ⟨22,common,by decide,by decide,by decide⟩
  exact ⟨concrete_candidates.1,concrete_candidates.2.1,concrete_candidates.2.2.1,
    concrete_candidates.2.2.2.1,common,ca,cb,cc,star,hna,hnb,hnc,ha,hb,hc,
    nt,nna,nnb,nnc,na,nb,nc⟩

theorem unanimous_relations_incompatible (t : Tree) (ht : Candidate t) :
    (Displays (clusters t) 0 1 2 → ¬ Displays (clusters t) 1 2 0) ∧
    (Nests (clusters t) 3 4 → ¬ Nests (clusters t) 6 1) :=
  table_incompatible (clusters t) (candidate_covered t ht)

end PurvisConsensus
