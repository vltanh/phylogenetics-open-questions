module

public import PairedMarkers.SourceDefs
public import PairedMarkers.Tree

public section
noncomputable section
namespace PairedMarkers.Proof
open Finset

variable {m n d : ℕ}

theorem snapp_valid (c : ℝ) (r u v : Fin d → ℝ) (hc : 0 < c)
    (hr : ∀ i, 0 ≤ r i) (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) :
    (snappRates c r u v).Valid := by
  refine ⟨hc,hr,fun i => (add_pos (hu i) (hv i)).le,?_⟩
  intro i x
  have pos := lt_min (hu i) (hv i)
  change 1 ≤ (if x then u i else v i) / min (u i) (v i)
  rw [one_le_div pos]
  split
  · exact min_le_left _ _
  exact min_le_right _ _

theorem snapp_mutation (c : ℝ) (r u v : Fin d → ℝ)
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) (i : Fin d) (x : Bool) :
    (snappRates c r u v).speed i * stationary (snappRates c r u v) i (!x) =
      if x then v i else u i := by
  have pos := lt_min (hu i) (hv i)
  have sum := add_pos (hv i) (hu i)
  cases x <;> simp [stationary,normAt,snappRates,← add_div] <;> field_simp <;> ring

theorem count_weight (B : BlockRates d) (hd : 0 < d) (x : Fin m → Fin d → Bool) :
    frontier B (rowsOf hd x) =
      ∏ i, B.weight i true ^ (greenCounts x i) * B.weight i false ^ (m - greenCounts x i) := by
  unfold frontier rowsOf
  rw [List.map_ofFn,List.prod_ofFn]
  change (∏ j, ∏ i, B.weight i (x j i)) = _
  rw [prod_comm]
  apply prod_congr rfl
  intro i _
  let p := fun j => x j i = true
  have card : (univ.filter (fun j => ¬p j)).card = m - greenCounts x i := by
    apply Nat.eq_sub_of_add_eq
    rw [add_comm]
    simpa [greenCounts,p] using (card_filter_add_card_filter_not (s := univ) p)
  have h : ∀ j, B.weight i (x j i) = if p j then B.weight i true else B.weight i false := by
    intro j
    unfold p
    cases x j i <;> rfl
  simp_rw [h]
  rw [prod_ite,prod_const,prod_const,card]
  rfl

theorem count_message (B : BlockRates d) (hd : 0 < d) (hm : m ≤ n)
    (r : Fin d → ℕ) (h : State n d → ℝ) :
    enumerate B (.sample (countTip hd hm r)) h =
      (∏ i, B.weight i true ^ (r i) * B.weight i false ^ (m - r i)) *
      ∑ x : Fibre m r, h (rowsState hd hm x.val) := by
  rw [enumerate,←Equiv.sum_comp (Fintype.equivFin (Fibre m r)).symm
    (fun x : Fibre m r => h (rowsState hd hm x.val)),mul_sum]
  apply sum_congr rfl
  intro j _
  let x := (Fintype.equivFin (Fibre m r)).symm j
  change frontier B (rowsOf hd x.val) * h (rowsState hd hm x.val) =
    _ * h (rowsState hd hm x.val)
  rw [count_weight,x.property]

theorem frontier_positive (B : BlockRates d) (hB : B.Valid) (x : List (Segment d)) :
    0 < frontier B x := by
  induction x with
  | nil => exact zero_lt_one
  | cons a x ih =>
    apply mul_pos _ ih
    unfold segmentWeight
    apply prod_pos
    intro i _
    cases a.val i
    · exact zero_lt_one
    exact weight_positive B hB _ _

theorem pruning_nonneg (B : BlockRates d) (hB : B.Valid)
    (T : Population n d) (ok : Admissible B T) (x : State n d) :
    0 ≤ prune B T x := by
  induction T generalizing x with
  | sample data =>
    rw [prune]
    apply sum_nonneg
    intro i _
    split
    · exact (frontier_positive _ hB _).le
    exact le_rfl
  | join L l R r ihL ihR =>
    rw [Admissible] at ok
    rw [prune]
    apply sum_nonneg
    intro a _
    apply sum_nonneg
    intro b _
    split
    · exact mul_nonneg (sum_nonneg fun i _ =>
        mul_nonneg (ihL ok.1 i) ((edge_subprob _ _ ok.2.1 n).1 i a))
        (sum_nonneg fun j _ => mul_nonneg (ihR ok.2.2.1 j) ((edge_subprob _ _ ok.2.2.2 n).1 j b))
    exact le_rfl

theorem joint_nonneg (B : BlockRates d) (hB : B.Valid) (seen : Fin d → Bool)
    (T : Population n d) (ok : Admissible B T) (h : Legal n (block B) seen → ℝ)
    (hh : Harmonic (block B) seen (boundaryWeight B seen) h) :
    0 ≤ joint B seen T h := by
  unfold joint
  exact sum_nonneg fun x _ => mul_nonneg (pruning_nonneg _ hB _ ok _) ((block_solution n B hB seen).2 h hh x).1

end PairedMarkers.Proof
