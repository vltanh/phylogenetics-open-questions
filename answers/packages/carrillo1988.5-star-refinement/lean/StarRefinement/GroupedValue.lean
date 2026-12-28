module
public import StarRefinement.Inflation
@[expose] public noncomputable section
namespace StarRefinement
open scoped BigOperators

theorem optimum_le_cost (d : Price α) (b : Fin k → Nat) (w : Fin k → List α) (A : Aln α k)
    (legal : aligns A w) : optimum d b w ≤ cost d b A := by
  obtain ⟨B,hb,value,best⟩ := optimum_attained d b w
  rw [← value]
  exact best A legal

theorem representative_alignment (d : Price α) (hd : good d) (g : Fin k → Option (Fin h))
    (v : Fin h → List α) (covered : ∀ a,∃ i,g i = some a) (A : Aln α k)
    (legal : aligns A (grouped g v)) :
    ∃ B : Aln α h, aligns B v ∧
      emptyOffset d g v+cost d (fun a => multiplicity g (some a)) B ≤ cost d (fun _ => 1) A := by
  classical
  let M := fun i j => pairCost d (proj A i j)
  let K := fun a => ((v a).map (fun x => d (some x) none)).sum
  have symm (i j : Fin k) : M i j = M j i := by
    dsimp only [M]
    rw [pairCost_proj d hd,pairCost_proj d hd]
    congr 1
    apply List.map_congr_left
    intro q hq
    exact hd.2.1 (q i) (q j)
  have diag (i : Fin k) : M i i = 0 := by simp [M,pairCost_proj d hd,hd.2.2]
  have nonneg (i j : Fin k) : 0 ≤ M i j := pairCost_nonneg d hd _
  have emptyColumn (i : Fin k) (hi : g i = none) : ∀ q ∈ A,q i = none := by
    apply word_empty
    rw [legal.2 i]
    simp [grouped,hi]
  have empty (i : Fin k) (hi : g i = none) (j : Fin k) (hj : g j = none) : M i j = 0 := by
    dsimp only [M]
    rw [pairCost_proj d hd]
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
    rw [emptyColumn i hi q hq,emptyColumn j hj q hq,hd.2.2 none]
  have cross (i : Fin k) (hi : g i = none) (a : Fin h) (j : Fin k) (hj : g j = some a) : M i j = K a := by
    dsimp only [M]
    rw [pairCost_proj d hd]
    have eq : (A.map (fun q => d (q i) (q j))).sum = (A.map (fun q => d (q j) none)).sum := by
      congr 1
      apply List.map_congr_left
      intro q hq
      rw [emptyColumn i hi q hq,hd.2.1 none]
    rw [eq,word_gap_sum d hd,legal.2 j]
    simp only [grouped,hj,Option.elim_some]
    rfl
  obtain ⟨r,bound⟩ := representative_le_matrix g M K covered symm diag nonneg empty cross
  let B := compact (mapRows A (fun a => (r a).val))
  have alignsB : aligns B v := by
    refine ⟨compact_clean _,?_⟩
    intro a
    rw [compact_word,mapRows_word,legal.2 (r a).val]
    simp only [grouped,(r a).property,Option.elim_some]
  have value : cost d (fun a => multiplicity g (some a)) B = representativeValue g M r := by
    rw [compact_cost d hd,cost_weighted_pair_sum d hd]
    simp_rw [mapRows_pairCost d hd A (fun a => (r a).val)]
    rfl
  have ordered : (∑ i,∑ j,if i < j then M i j else 0) = cost d (fun _ => 1) A :=
    (cost_pair_sum d hd A).symm
  have constant : (multiplicity g none:ℝ)*∑ a,(multiplicity g (some a):ℝ)*K a = emptyOffset d g v := rfl
  rw [ordered,constant] at bound
  refine ⟨B,alignsB,?_⟩
  rw [value]
  linarith

/-- Manuscript theorem `dp`, in the original concrete alignment model. -/
theorem grouped_value_core (d : Price α) (hd : good d) (g : Fin k → Option (Fin h))
    (v : Fin h → List α) (covered : ∀ a,∃ i,g i = some a) :
    optimum d (fun _ => 1) (grouped g v) =
      emptyOffset d g v+optimum d (fun a => multiplicity g (some a)) v := by
  apply le_antisymm
  · obtain ⟨B,legal,value,best⟩ := optimum_attained d (fun a => multiplicity g (some a)) v
    have lower := optimum_le_cost d (fun _ => 1) (grouped g v) (compact (inflateRows g B)) (inflate_legal g B v legal)
    rwa [inflate_cost d hd g B v legal,value] at lower
  · obtain ⟨A,legal,value,best⟩ := optimum_attained d (fun _ => 1) (grouped g v)
    obtain ⟨B,legalB,bound⟩ := representative_alignment d hd g v covered A legal
    have lower := optimum_le_cost d (fun a => multiplicity g (some a)) v B legalB
    rw [value] at bound
    linarith

end StarRefinement
