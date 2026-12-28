module

public import ParsimonyMatching.Matching

@[expose] public noncomputable section

open ParsimonyMatching Finset

namespace ParsimonyMatchingProof

/-- `eq:mixed` Residual site certificates combine with any upper bound on cherry savings. -/
theorem mixed_score_bound {Site : Type} [DecidableEq Site]
    (sites : Finset Site) (score lower weight : Site → ℚ)
    (doubletons savings feasibleSaving : ℚ)
    (hw : ∀ j ∈ sites, 0 ≤ weight j)
    (hl : ∀ j ∈ sites, lower j ≤ score j)
    (hm : feasibleSaving ≤ savings) :
    2 * doubletons - savings + ∑ j ∈ sites, weight j * lower j ≤
      2 * doubletons - feasibleSaving + ∑ j ∈ sites, weight j * score j := by
  exact add_le_add (sub_le_sub_left hm _) (sum_le_sum fun j hj =>
    mul_le_mul_of_nonneg_left (hl _ hj) (hw _ hj))

lemma matching_capacity {X : Type} [DecidableEq X] (m : Finset (Finset X)) (b : Finset X)
    (hm : isMatching m) (ho : Odd b.card) :
    2 * (m.filter (· ⊆ b)).card ≤ b.card - 1 := by
  let a := m.filter (· ⊆ b)
  have hsub : a.biUnion id ⊆ b := by
    intro x hx
    obtain ⟨p,hp,h⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp hp).2 h
  have hd : (a : Set (Finset X)).PairwiseDisjoint id := fun _ hi _ hj h =>
    hm.2 _ (mem_filter.mp hi).1 _ (mem_filter.mp hj).1 h
  have he : (a.biUnion id).card = a.card * 2 := by
    rw [card_biUnion hd]
    simpa using sum_congr (s₁ := a) (s₂ := a) (f := card) (g := fun _ => 2) rfl
      (fun _ hi => hm.1 _ (mem_filter.mp hi).1)
  have h := card_le_card hsub
  rw [he] at h
  obtain ⟨k,hk⟩ := ho
  change 2 * a.card ≤ b.card - 1
  omega

/-- `eq:dual` Rational vertex and odd-set weights cover each matching. -/
theorem dual_upper_bound {X : Type} [Fintype X] [DecidableEq X]
    (matching oddSets : Finset (Finset X))
    (weight : Finset X → ℚ) (y : X → ℚ) (z : Finset X → ℚ)
    (hm : isMatching matching) (hy : ∀ x, 0 ≤ y x)
    (hz : ∀ b ∈ oddSets, 0 ≤ z b) (ho : ∀ b ∈ oddSets, Odd b.card)
    (hcover : ∀ p ∈ matching,
      weight p ≤ (∑ x ∈ p, y x) + ∑ b ∈ oddSets, if p ⊆ b then z b else 0) :
    weightOf weight matching ≤ matchingDualCost y oddSets z := by
  have hd : (matching : Set (Finset X)).PairwiseDisjoint id :=
    fun _ hi _ hj h => hm.2 _ hi _ hj h
  unfold weightOf matchingDualCost
  refine (sum_le_sum hcover).trans ?_
  rw [sum_add_distrib]
  refine add_le_add ?_ ?_
  · have e := sum_biUnion (f := y) hd
    exact e.ge.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => hy _))
  rw [sum_comm]
  refine sum_le_sum fun b hb => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hz _ hb)
  have hc := matching_capacity matching b hm (ho _ hb)
  have hodd := ho _ hb
  obtain ⟨k,hk⟩ := hodd
  have h' : 2 * (matching.filter (· ⊆ b)).card + 1 ≤ b.card := by omega
  have h'' : (2:ℚ) * (matching.filter (· ⊆ b)).card + 1 ≤ b.card := by exact_mod_cast h'
  linarith

/-- `prop:force` A penalty exceeding the incumbent margin forces a split. -/
theorem incumbent_forces_split (U L weight score : ℚ) (displayed : Prop)
    (hscore : score ≤ U) (hforce : U < L + weight)
    (hpenalty : ¬ displayed → L + weight ≤ score) :
    displayed := by
  by_contra h
  exact hforce.not_ge ((hpenalty h).trans hscore)

/-- `prop:recode` Every changed edge changes its endpoint state indicators. -/
theorem indicator_edge_identity {State : Type} [Fintype State] [DecidableEq State]
    (a b : State) :
    (∑ x : State, (if (a = x ↔ b = x) then (0 : ℚ) else 1)) =
      if a = b then 0 else 2 := by
  by_cases hab : a = b
  · simp [hab]
  have he (x : State) : (if a = x ↔ b = x then (0:ℚ) else 1) =
      (if a = x then 1 else 0) + (if b = x then 1 else 0) := by
    by_cases h : a = x
    · subst x; simp [Ne.symm hab]
    by_cases h' : b = x <;> simp [h,h']
  simp_rw [he]
  simp [sum_add_distrib,hab]
  norm_num

/-- `prop:recode` Independent indicator minima lower-bound the original score. -/
theorem indicator_score_bound {State : Type} [Fintype State]
    (original : ℚ) (binaryOpt induced : State → ℚ)
    (hmin : ∀ a, binaryOpt a ≤ induced a) (hcost : (∑ a, induced a) = 2 * original) :
    (∑ a, binaryOpt a) / 2 ≤ original := by
  have he := sum_le_sum (s := univ) (fun i _ => hmin i)
  linarith

end ParsimonyMatchingProof
