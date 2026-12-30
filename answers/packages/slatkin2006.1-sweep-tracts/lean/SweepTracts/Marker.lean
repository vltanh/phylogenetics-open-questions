module

public import SweepTracts.Rows
public import SweepTracts.Profile

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts

variable {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]
variable (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1)
variable (σ : A → Bool) (last : I) (ρ : List (RootRows A I))

include hw in
theorem branch_marker (s : List (A → I)) (S : Finset I)
    (h : branchFree w σ last ρ S s) (a b c : A) :
    mean (productLaw w) (fun x => if branchMatch σ last ρ s a b c x then 0 else 1) =
      (2/3) * stayApart (matrices w s) a b := by
  induction s generalizing S a b with
  | nil =>
    by_cases hab : a = b
    · simp [hab,matching_pair,mean,matrices,stayApart]
    have hh := root_mean w hw σ last ρ S h (.inl a) (.inl b) (.inr c)
      (by simp [distinct,hab])
    unfold rootSignal dissent at hh
    rw [mean_shift w _ _ hw,sub_eq_zero] at hh
    simpa [matrices,stayApart,branchMatch,hab] using hh
  | cons j s ih =>
    rw [branchFree] at h
    by_cases hab : a = b
    · simp [hab,matching_pair,mean,matrices,stayApart]
    rw [mean_splice w hw (rowSet j)]
    have he (x u : I → A) :
        branchMatch σ last ρ (j::s) a b c (splice (rowSet j) x u) =
        branchMatch σ last ρ s (x (j a)) (x (j b)) c u := by
      have hj (t) : splice (rowSet j) x u (j t) = x (j t) := by simp [splice,own_row]
      rw [branchMatch,ite_eq_right hab,hj,hj]
      exact branch_independent w σ last ρ s _ h.2.2 _ _ _ _ _
        (fun i hi => by simp [splice,show i ∉ rowSet j from fun hm =>
          hi (Finset.mem_union_right _ hm)])
    simp_rw [he,ih _ h.2.2]
    rw [marginal_pair w hw _ _ (h.1.ne hab) (fun u v => 2/3 * stayApart (matrices w s) u v)]
    simp only [matrices,List.map_cons,stayApart,hab,↓reduceIte,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

include hw in
/-- `prop:marker` Probability of discordance from a recursion on distinct pairs. -/
theorem tree_marker (s : List (A → I)) (S : Finset I)
    (pick : (I → A) → A × A × A) (hp : terminal w S pick) (h : branchFree w σ last ρ S s) :
    mean (productLaw w) (score (treeMatch σ last ρ s pick)) =
      1 - (2/3) * mean (productLaw w)
        (fun x => stayApart (matrices w s) (pick x).1 (pick x).2.1) := by
  let C := treeMatch σ last ρ s pick
  have he : score C = fun x => 1 - (if C x then 0 else 1) := by
    ext x
    unfold score
    split <;> norm_num
  have hm : mean (productLaw w) (fun x => if C x then 0 else 1) = 2/3 *
      mean (productLaw w) (fun x => stayApart (matrices w s) (pick x).1 (pick x).2.1) := by
    rw [mean_splice w hw S]
    unfold C
    simp_rw [tree_splice w σ last ρ s S pick hp h,
      branch_marker w hw σ last ρ s S h]
    simp [mean, Finset.mul_sum, mul_left_comm]
  change mean (productLaw w) (score C) = _
  rw [he,← hm]
  simp [mean,mul_sub,Finset.sum_sub_distrib,product_mass w hw]

end SweepTracts
