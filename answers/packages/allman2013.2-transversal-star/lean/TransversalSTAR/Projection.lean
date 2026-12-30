module

public import TransversalSTAR.Pruning

@[expose] public section
namespace TransversalSTAR

open scoped BigOperators

variable {σ α : Type*} [Fintype σ] [DecidableEq σ] [Fintype α] [DecidableEq α]

section Uniform

theorem sum_ind_finset (C : Finset α) : (∑ a : α, ind (a ∈ C)) = (C.card : ℝ) := by
  classical
  calc
    (∑ a : α, ind (a ∈ C)) = ∑ a : α, if a ∈ C then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : a ∈ C <;> simp [ind, h]
    _ = (C.card : ℝ) := by
      rw [Finset.sum_ite_mem_eq]
      simp

omit [Fintype σ] [DecidableEq σ] in
theorem uniformChoice_normalized (samples : σ → Finset α)
    (hs : ∀ s, (samples s).Nonempty) (s : σ) :
    (∑ a, uniformChoice samples s a) = 1 := by
  simp only [uniformChoice, div_eq_mul_inv, ← Finset.sum_mul]
  rw [sum_ind_finset]
  have hc : (samples s).card ≠ 0 := Nat.ne_of_gt (Finset.card_pos.mpr (hs s))
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hc)

omit [Fintype σ] [DecidableEq σ] in
theorem uniformChoice_region (samples : σ → Finset α) (s : σ) (C : Finset α) :
    regionMass (uniformChoice samples) s C =
      ((samples s ∩ C).card : ℝ) / (samples s).card := by
  unfold regionMass uniformChoice
  simp only [div_eq_mul_inv]
  calc
    (∑ a, (ind (a ∈ samples s) * ((samples s).card : ℝ)⁻¹) * ind (a ∈ C)) =
        ∑ a, ind (a ∈ samples s ∩ C) * ((samples s).card : ℝ)⁻¹ := by
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.mem_inter, ind_and]
          ring
    _ = ((samples s ∩ C).card : ℝ) * ((samples s).card : ℝ)⁻¹ := by
          rw [← Finset.sum_mul, sum_ind_finset]

end Uniform

section LocalFormula

private def paired (i j s : σ) : Prop := s = i ∨ s = j

private instance (i j s : σ) : Decidable (paired i j s) :=
  inferInstanceAs (Decidable (s = i ∨ s = j))

omit [Fintype σ] [DecidableEq σ] [Fintype α] [DecidableEq α] in
private theorem pair_forall (L : Finset α) (u : σ → α) (i j : σ) :
    (∀ s, paired i j s → u s ∈ L) ↔ (u i ∈ L ∧ u j ∈ L) := by
  constructor
  · intro h
    exact ⟨h i (Or.inl rfl), h j (Or.inr rfl)⟩
  · rintro ⟨hi, hj⟩ s (rfl | rfl) <;> assumption

omit [Fintype σ] [DecidableEq σ] [Fintype α] [DecidableEq α] in
private theorem others_forall (R : Finset α) (u : σ → α) (i j : σ) :
    (∀ s, ¬paired i j s → u s ∉ R) ↔ ¬∃ s, s ≠ i ∧ s ≠ j ∧ u s ∈ R := by
  constructor
  · intro h ⟨s, hi, hj, hs⟩
    exact h s (by simp [paired, hi, hj]) hs
  · intro h s hs hm
    have hi : s ≠ i := fun he => hs (Or.inl he)
    have hj : s ≠ j := fun he => hs (Or.inr he)
    exact h ⟨s, hi, hj, hm⟩

omit [DecidableEq σ] [Fintype α] [DecidableEq α] in
/-- The branch indicator is a difference of two products of single-species factors. -/
private theorem oriented_product_identity (L R : Finset α) (u : σ → α) (i j : σ) :
    orientedScore L R u i j =
      (∏ s, ind (paired i j s → u s ∈ L)) -
        ∏ s, ind ((paired i j s → u s ∈ L) ∧
          (¬paired i j s → u s ∉ R)) := by
  classical
  rw [prod_ind, prod_ind]
  have hsplit :
      (∀ s, (paired i j s → u s ∈ L) ∧ (¬paired i j s → u s ∉ R)) ↔
        (∀ s, paired i j s → u s ∈ L) ∧ (∀ s, ¬paired i j s → u s ∉ R) :=
          forall_and
  simp only [hsplit, pair_forall, others_forall]
  unfold orientedScore orientedEvent
  simp only [ind_and, ind_not]
  ring

private theorem pair_product (a : σ → ℝ) (i j : σ) (hij : i ≠ j) :
    (∏ s, if paired i j s then a s else 1) = a i * a j := by
  classical
  calc
    (∏ s, if paired i j s then a s else 1) =
        (if paired i j i then a i else 1) * (if paired i j j then a j else 1) := by
          apply Fintype.prod_eq_mul i j hij
          intro s hs
          simp [paired, hs.1, hs.2]
    _ = a i * a j := by simp [paired]

omit [Fintype σ] [DecidableEq σ] [DecidableEq α] in
private theorem mass_complement (q : σ → α → ℝ)
    (hq : ∀ s, ∑ a, q s a = 1) (s : σ) (R : Finset α) :
    (∑ a, q s a * ind (a ∉ R)) = 1 - regionMass q s R := by
  simp_rw [ind_not, mul_sub, mul_one]
  rw [Finset.sum_sub_distrib, hq]
  rfl

omit [DecidableEq α] in
/-- Exact local expectation obtained by multiplying occupancy factors. -/
theorem oriented_mean (q : σ → α → ℝ) (hq : ∀ s, ∑ a, q s a = 1)
    (L R : Finset α) (i j : σ) (hij : i ≠ j) :
    (∑ u : σ → α, jointWeight q u * orientedScore L R u i j) =
      localMean q L R i j := by
  classical
  simp_rw [oriented_product_identity, mul_sub]
  rw [Finset.sum_sub_distrib,
    product_expectation q (fun s a => ind (paired i j s → a ∈ L)),
    product_expectation q (fun s a => ind
      ((paired i j s → a ∈ L) ∧ (¬paired i j s → a ∉ R)))]
  have hb (s : σ) :
      (∑ a, q s a * ind (paired i j s → a ∈ L)) =
        if paired i j s then regionMass q s L else 1 := by
    by_cases hs : paired i j s
    · simp [hs, regionMass]
    · simp [hs, hq]
  have hn (s : σ) :
      (∑ a, q s a * ind ((paired i j s → a ∈ L) ∧
        (¬paired i j s → a ∉ R))) =
          (if paired i j s then regionMass q s L else 1) *
            (if paired i j s then 1 else 1 - regionMass q s R) := by
    by_cases hs : paired i j s
    · simp [hs, regionMass]
    · simpa [hs] using mass_complement q hq s R
  simp_rw [hb, hn]
  rw [Finset.prod_mul_distrib]
  simp only [pair_product _ i j hij]
  have havoid :
      (∏ s, if paired i j s then 1 else 1 - regionMass q s R) =
        avoidOthers (fun s => regionMass q s R) i j := by
    unfold avoidOthers
    apply Finset.prod_congr rfl
    intro s _
    by_cases hs : s = i ∨ s = j <;> simp [paired, hs]
  rw [havoid]
  unfold localMean
  ring

end LocalFormula

section PrunedTree

omit [Fintype σ] [DecidableEq σ] [Fintype α] in
theorem prunedDepth_zero (T : Tree α) (u : σ → α) (i j : σ)
    (h : ¬(u i ∈ T.leaves ∧ u j ∈ T.leaves)) : prunedDepth u i j T = 0 := by
  classical
  cases T with
  | leaf a => rfl
  | fork l r =>
      have hl : ¬(u i ∈ l.leaves ∧ u j ∈ l.leaves) := by
        intro hp
        exact h ⟨Finset.mem_union_left _ hp.1, Finset.mem_union_left _ hp.2⟩
      have hr : ¬(u i ∈ r.leaves ∧ u j ∈ r.leaves) := by
        intro hp
        exact h ⟨Finset.mem_union_right _ hp.1, Finset.mem_union_right _ hp.2⟩
      simp [prunedDepth, hl, hr]

omit [Fintype σ] [DecidableEq σ] [Fintype α] in
theorem eventDepth_zero (T : Tree α) (u : σ → α) (i j : σ)
    (h : ¬(u i ∈ T.leaves ∧ u j ∈ T.leaves)) : eventDepth u i j T = 0 := by
  classical
  induction T with
  | leaf a => rfl
  | fork l r ihl ihr =>
      have hl : ¬(u i ∈ l.leaves ∧ u j ∈ l.leaves) := by
        intro hp
        exact h ⟨Finset.mem_union_left _ hp.1, Finset.mem_union_left _ hp.2⟩
      have hr : ¬(u i ∈ r.leaves ∧ u j ∈ r.leaves) := by
        intro hp
        exact h ⟨Finset.mem_union_right _ hp.1, Finset.mem_union_right _ hp.2⟩
      simp [eventDepth, ihl hl, ihr hr, orientedScore, orientedEvent, ind, hl, hr]

omit [Fintype σ] [DecidableEq σ] [Fintype α] [DecidableEq α] in
private theorem occupied_iff_other (L R : Finset α) (u : σ → α) (i j : σ)
    (hd : Disjoint L R) (hi : u i ∈ L) (hj : u j ∈ L) :
    (∃ s, s ≠ i ∧ s ≠ j ∧ u s ∈ R) ↔ (∃ s, u s ∈ R) := by
  constructor
  · rintro ⟨s, _, _, hs⟩
    exact ⟨s, hs⟩
  · rintro ⟨s, hs⟩
    refine ⟨s, ?_, ?_, hs⟩
    · intro heq
      subst s
      exact Finset.disjoint_left.mp hd hi hs
    · intro heq
      subst s
      exact Finset.disjoint_left.mp hd hj hs

omit [DecidableEq σ] [Fintype α] in
/-- The path recursion equals the sum over precisely the surviving branching ancestors. -/
theorem prunedDepth_eq_eventDepth (T : Tree α) (hT : T.Valid)
    (u : σ → α) (i j : σ) : prunedDepth u i j T = eventDepth u i j T := by
  classical
  induction T with
  | leaf a => rfl
  | fork l r ihl ihr =>
      rcases hT with ⟨hvl, hvr, hd⟩
      by_cases hl : u i ∈ l.leaves ∧ u j ∈ l.leaves
      · have hr : ¬(u i ∈ r.leaves ∧ u j ∈ r.leaves) := by
          intro hp
          exact Finset.disjoint_left.mp hd hl.1 hp.1
        have hoc := occupied_iff_other l.leaves r.leaves u i j hd hl.1 hl.2
        simp [prunedDepth, eventDepth, hl, hr, ihl hvl,
          eventDepth_zero r u i j hr, orientedScore, orientedEvent, hoc, ind]
      · by_cases hr : u i ∈ r.leaves ∧ u j ∈ r.leaves
        · have hoc := occupied_iff_other r.leaves l.leaves u i j hd.symm hr.1 hr.2
          simp [prunedDepth, eventDepth, hl, hr, ihr hvr,
            eventDepth_zero l u i j hl, orientedScore, orientedEvent, hoc, ind]
        · simp [prunedDepth, eventDepth, hl, hr,
            eventDepth_zero l u i j hl, eventDepth_zero r u i j hr,
            orientedScore, orientedEvent, ind]

theorem eventDepth_mean (q : σ → α → ℝ) (hq : ∀ s, ∑ a, q s a = 1)
    (T : Tree α) (i j : σ) (hij : i ≠ j) :
    (∑ u : σ → α, jointWeight q u * eventDepth u i j T) = fastDepth q i j T := by
  classical
  induction T with
  | leaf a => simp [eventDepth, fastDepth]
  | fork l r ihl ihr =>
      simp only [eventDepth, fastDepth, mul_add, Finset.sum_add_distrib]
      rw [ihl, ihr, oriented_mean q hq _ _ i j hij, oriented_mean q hq _ _ i j hij]

/-- The occupancy formula computes the exact transversal average. -/
theorem projection_formula (q : σ → α → ℝ) (hq : ∀ s, ∑ a, q s a = 1)
    (T : Tree α) (hT : T.Valid) (i j : σ) (hij : i ≠ j) :
    projectedDepth q T i j = fastDepth q i j T := by
  unfold projectedDepth
  simp_rw [prunedDepth_eq_eventDepth T hT]
  exact eventDepth_mean q hq T i j hij

theorem star_formula (q : σ → α → ℝ) (hq : ∀ s, ∑ a, q s a = 1)
    (T : Tree α) (hT : T.Valid) (i j : σ) (hij : i ≠ j) :
    projectedSTAR q T i j = 2 * ((Fintype.card σ : ℝ) - fastDepth q i j T) := by
  simp only [projectedSTAR, hij, ite_false]
  rw [projection_formula q hq T hT i j hij]

/-- The STAR matrix is the average of the literal pruned-tree matrices. -/
theorem star_literal_average (q : σ → α → ℝ) (hq : ∀ s, ∑ a, q s a = 1)
    (T : Tree α) (i j : σ) (hij : i ≠ j) :
    projectedSTAR q T i j = ∑ u : σ → α, jointWeight q u *
      (2 * ((Fintype.card σ : ℝ) -
        Tree.optionDepth (u i) (u j) (T.retain (selected u)))) := by
  simp only [projectedSTAR, hij, ite_false, projectedDepth, depth_after_literal_pruning]
  have hmass := joint_mass q hq
  calc
    2 * ((Fintype.card σ : ℝ) - ∑ u : σ → α, jointWeight q u * prunedDepth u i j T) =
        (∑ u : σ → α, jointWeight q u) * (2 * (Fintype.card σ : ℝ)) -
          2 * ∑ u : σ → α, jointWeight q u * prunedDepth u i j T := by rw [hmass]; ring
    _ = ∑ u : σ → α, jointWeight q u * (2 * ((Fintype.card σ : ℝ) - prunedDepth u i j T)) := by
          rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro u _
          ring

end PrunedTree

end TransversalSTAR
