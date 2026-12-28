import SplitCollapse.Defs

namespace SplitCollapse
open scoped BigOperators
noncomputable section

theorem marginal_expectation {Ω Y : Type*} [Fintype Ω] [Fintype Y]
    [DecidableEq Y] (μ : Ω → ℝ) (f : Ω → Y) (g : Y → ℝ) :
    expectation μ (fun ω => g (f ω)) = expectation (finiteMarginal μ f) g := by
  classical
  unfold expectation finiteMarginal
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  simp [ite_mul, eq_comm]

theorem event_mass_nonnegative {Ω : Type*} [Fintype Ω]
    (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (E : Ω → Prop) [DecidablePred E] :
    0 ≤ eventMass μ E := by
  unfold eventMass
  exact Finset.sum_nonneg (fun ω _ => by split_ifs; exact hμ ω; exact le_rfl)

theorem event_mass_mono {Ω : Type*} [Fintype Ω]
    (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (E F : Ω → Prop)
    [DecidablePred E] [DecidablePred F] (hEF : ∀ ω, E ω → F ω) :
    eventMass μ E ≤ eventMass μ F := by
  unfold eventMass
  apply Finset.sum_le_sum
  intro ω _
  by_cases hE : E ω
  · simp [hE, hEF ω hE]
  · simp only [hE, if_false]
    split_ifs
    · exact hμ ω
    · exact le_rfl

theorem event_complement {Ω : Type*} [Fintype Ω]
    (μ : Ω → ℝ) (E : Ω → Prop) [DecidablePred E] :
    eventMass μ E + eventMass μ (fun ω => ¬ E ω) = ∑ ω, μ ω := by
  classical
  unfold eventMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : E ω <;> simp [h]

theorem finite_markov {Ω : Type*} [Fintype Ω]
    (μ f : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (hf : ∀ ω, 0 ≤ f ω)
    (a : ℝ) (ha : 0 < a) (E : Ω → Prop) [DecidablePred E]
    (hE : ∀ ω, E ω → a ≤ f ω) :
    eventMass μ E ≤ expectation μ f / a := by
  apply (le_div_iff₀ ha).mpr
  unfold eventMass expectation
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro ω _
  by_cases h : E ω
  · simp only [h, if_true]
    exact mul_le_mul_of_nonneg_left (hE ω h) (hμ ω)
  · simp only [h, if_false, zero_mul]
    exact mul_nonneg (hμ ω) (hf ω)

theorem finite_union_bound {Ω J : Type*} [Fintype Ω] [DecidableEq J]
    (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (s : Finset J)
    (E : J → Ω → Prop) [∀ j, DecidablePred (E j)] :
    eventMass μ (fun ω => ∃ j ∈ s, E j ω) ≤ ∑ j ∈ s, eventMass μ (E j) := by
  classical
  unfold eventMass
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro ω _
  by_cases h : ∃ j ∈ s, E j ω
  · obtain ⟨j, hj, hE⟩ := h
    rw [if_pos ⟨j, hj, hE⟩]
    have hsingle := Finset.single_le_sum
      (s := s) (f := fun j => if E j ω then μ ω else 0)
      (fun j _ => by split_ifs; exact hμ ω; exact le_rfl) hj
    simpa [hE] using hsingle
  · rw [if_neg h]
    exact Finset.sum_nonneg (fun j _ => by split_ifs; exact hμ ω; exact le_rfl)

theorem finite_union_uniform {Ω J : Type*} [Fintype Ω] [DecidableEq J]
    (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (s : Finset J)
    (E : J → Ω → Prop) [∀ j, DecidablePred (E j)] (ε : ℝ)
    (hE : ∀ j ∈ s, eventMass μ (E j) ≤ ε) :
    eventMass μ (fun ω => ∃ j ∈ s, E j ω) ≤ s.card * ε := by
  calc
    eventMass μ (fun ω => ∃ j ∈ s, E j ω) ≤ ∑ j ∈ s, eventMass μ (E j) :=
      finite_union_bound μ hμ s E
    _ ≤ ∑ _j ∈ s, ε := Finset.sum_le_sum hE
    _ = s.card * ε := by simp

theorem bounded_success_on_common_event {Ω : Type*} [Fintype Ω]
    (μ f : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (hμsum : ∑ ω, μ ω = 1)
    (hf : ∀ ω, f ω ≤ 1) (G : Ω → Prop) [DecidablePred G]
    (a δ : ℝ) (ha : a ≤ 1) (hG : eventMass μ G ≥ 1 - δ)
    (hcommon : ∀ ω, G ω → f ω = a) :
    expectation μ f ≤ δ + (1 - δ) * a := by
  have hpoint : expectation μ f ≤
      a * eventMass μ G + eventMass μ (fun ω => ¬ G ω) := by
    unfold expectation eventMass
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro ω _
    by_cases h : G ω
    · simp [h, hcommon ω h, mul_comm]
    · simp only [h, if_false, not_false_eq_true, if_true, mul_zero, zero_add]
      simpa using mul_le_mul_of_nonneg_left (hf ω) (hμ ω)
  have hsum := event_complement μ G
  rw [hμsum] at hsum
  have hm := mul_le_mul_of_nonneg_left hG (sub_nonneg.mpr ha)
  nlinarith

theorem many_hypotheses_success {H Ω : Type*} [Fintype H] [Fintype Ω]
    (hH : 0 < Fintype.card H) (μ f : H → Ω → ℝ) (G : H → Ω → Prop)
    [∀ h, DecidablePred (G h)] (a : H → ℝ) (δ : ℝ)
    (hμ : ∀ h ω, 0 ≤ μ h ω) (hμsum : ∀ h, ∑ ω, μ h ω = 1)
    (hf : ∀ h ω, f h ω ≤ 1) (ha : ∀ h, a h ≤ 1)
    (hasum : ∑ h, a h = 1) (hG : ∀ h, eventMass (μ h) (G h) ≥ 1 - δ)
    (hcommon : ∀ h ω, G h ω → f h ω = a h) :
    (∑ h, expectation (μ h) (f h)) / Fintype.card H ≤
      δ + (1 - δ) / Fintype.card H := by
  have hc : (0 : ℝ) < Fintype.card H := by exact_mod_cast hH
  apply (div_le_iff₀ hc).mpr
  calc
    ∑ h, expectation (μ h) (f h) ≤ ∑ h, (δ + (1 - δ) * a h) := by
      apply Finset.sum_le_sum
      intro h _
      exact bounded_success_on_common_event (μ h) (f h) (hμ h) (hμsum h)
        (hf h) (G h) (a h) δ (ha h) (hG h) (hcommon h)
    _ = (δ + (1 - δ) / Fintype.card H) * Fintype.card H := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hasum]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      field_simp [ne_of_gt hc] <;> ring

end
end SplitCollapse
