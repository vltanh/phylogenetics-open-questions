module
public import SiteConsistency.DPCut
@[expose] public noncomputable section
namespace SiteConsistency.DP

theorem value (B : Finset Span) (w : Span → Nat) (ok : ∀ e∈B,valid e)
    (pos : ∀ e∈B,0<w e) (a b : Nat) (_hab : a≤b) :
    optimum B w a b=whole B w a b+bestChild B w a b := by
  classical
  obtain ⟨H,hBest⟩ := best_attained B w a b
  have best := (best_iff B w a b H).mp hBest
  let stripped := H.erase (a,b)
  have strippedFeasible : stripped∈feasible B a b :=
    feasible_of_subset best.1 (Finset.erase_subset _ _) (fun _ he => feasible_bounds best.1 (Finset.mem_of_mem_erase he))
  have strippedAbsent : (a,b)∉stripped := Finset.notMem_erase _ _
  have restoreEq := restore_erase_best B w pos a b H hBest
  have scoreEq : optimum B w a b=whole B w a b+score w stripped := by
    rw [← best.2,← restoreEq,restore_score B w a b stripped strippedAbsent]
  apply le_antisymm
  · have upper : score w stripped≤bestChild B w a b := by
      change score w stripped≤ max (optimum B w (a+1) b)
        ((ends B a b).sup (fun k => optimum B w a k+optimum B w (k+1) b))
      rcases decompose B ok a b stripped strippedFeasible strippedAbsent with skip | ⟨k,hk,L,R,left,right,same⟩
      · exact (score_le_opt skip).trans (le_max_left _ _)
      · have disjoint := split_disjoint ok left right
        have sumEq : score w stripped=score w L+score w R := by
          rw [same,score,Finset.sum_union disjoint]
          rfl
        rw [sumEq]
        have hsup : optimum B w a k+optimum B w (k+1) b≤
            (ends B a b).sup (fun j => optimum B w a j+optimum B w (j+1) b) := Finset.le_sup (f := fun j => optimum B w a j+optimum B w (j+1) b) hk
        exact (Nat.add_le_add (score_le_opt left) (score_le_opt right)).trans (hsup.trans (le_max_right _ _))
    omega
  · have lowerSkip : whole B w a b+optimum B w (a+1) b≤optimum B w a b := by
      obtain ⟨K,hK,equal⟩ := optimum_attained B w (a+1) b
      have parent := feasible_mono hK (by omega : a≤a+1) le_rfl
      have upper := score_le_opt (w := w) (restore_feasible parent)
      rw [restore_score B w a b K (skip_absent hK),equal] at upper
      exact upper
    have lowerSplit (k : Nat) (hk : k∈ends B a b) :
        whole B w a b+(optimum B w a k+optimum B w (k+1) b)≤optimum B w a b := by
      have entries := Finset.mem_filter.mp hk
      have kb := Finset.mem_range.mp entries.1
      have ak : a≤k := ok _ entries.2
      obtain ⟨L,left,hL⟩ := optimum_attained B w a k
      obtain ⟨R,right,hR⟩ := optimum_attained B w (k+1) b
      have parent := union_feasible ak kb left right
      have upper := score_le_opt (w := w) (restore_feasible parent)
      rw [restore_score B w a b (L∪R) (split_absent ak kb left right)] at upper
      have sumEq : score w (L∪R)=score w L+score w R := by
        exact Finset.sum_union (split_disjoint ok left right)
      rwa [sumEq,hL,hR] at upper
    have lowerSup : whole B w a b+(ends B a b).sup (fun k => optimum B w a k+optimum B w (k+1) b)≤optimum B w a b := by
      by_cases has : (ends B a b).Nonempty
      · obtain ⟨k,hk,equal⟩ := Finset.exists_mem_eq_sup (ends B a b) has (fun k => optimum B w a k+optimum B w (k+1) b)
        rw [equal]
        exact lowerSplit k hk
      · have empty : ends B a b=∅ := Finset.not_nonempty_iff_eq_empty.mp has
        rw [empty]
        change whole B w a b≤optimum B w a b
        omega
    change whole B w a b+max (optimum B w (a+1) b)
      ((ends B a b).sup (fun k => optimum B w a k+optimum B w (k+1) b))≤optimum B w a b
    omega

end SiteConsistency.DP
