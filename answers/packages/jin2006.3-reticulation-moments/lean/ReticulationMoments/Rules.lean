module

public import ReticulationMoments.Rectangle

set_option autoImplicit false

@[expose] public section

namespace ReticulationMoments.Proof

open MeasureTheory Finset

noncomputable section

variable {R I : Type} {X : I → Type}

open scoped Classical

def Rule {α : Type} [TopologicalSpace α] (L : (α → ℝ) → ℝ) : Prop :=
  ∀ {J : Type} [Fintype J] (w : J → ℝ) (f : J → α → ℝ), (∀ j, Continuous (f j)) →
    L (fun x => ∑ j, w j * f j x) = ∑ j, w j * L (f j)

def expect (μ : Law R) (f : Point R → ℝ) := ∫ g, f g ∂(μ : Measure (Point R))

def evalAt {J : Type} [Fintype J] (p : J → Point R) (w : J → ℝ) (f : Point R → ℝ) :=
  ∑ j, w j * f (p j)

lemma compact_int {α : Type} [MeasurableSpace α] [TopologicalSpace α] [CompactSpace α]
    [OpensMeasurableSpace α] (μ : ProbabilityMeasure α) {f : α → ℝ} (c : Continuous f) :
    Integrable f (μ : Measure α) :=
  c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma expect_rule [Fintype R] (μ : Law R) : Rule (expect μ) := by
  intro J _ w f hf
  unfold expect
  rw [integral_finsetSum _ (fun j _ => (compact_int μ (hf j)).const_mul (w j))]
  simp_rw [integral_const_mul]

lemma eval_rule {J : Type} [Fintype J] (p : J → Point R) (w : J → ℝ) : Rule (evalAt p w) := by
  intro K _ c f _
  unfold evalAt
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro j _
  ring

variable [Fintype R] [DecidableEq R] [Fintype I]

lemma forward (m : Model R I X) {L K : (Point R → ℝ) → ℝ} (l : Rule L) (k : Rule K)
    (hm : ∀ a : R → ℕ, (∀ r, a r ≤ degree m r) → L (monoTerm a) = K (monoTerm a)) :
    ∀ x, L (observation m x) = K (observation m x) := by
  intro x
  obtain ⟨w,h⟩ := observation_expansion m x
  rw [funext h,l w (fun u => monoTerm (powers m u)) (fun _ => mono_continuous _),
    k w (fun u => monoTerm (powers m u)) (fun _ => mono_continuous _)]
  exact sum_congr rfl fun u _ => congrArg (w u * ·) (hm _ (powers_le m u))

lemma inverse [∀ i, Fintype (X i)] (m : Model R I X) (left : hasLeftInverse m)
    {L K : (Point R → ℝ) → ℝ} (l : Rule L) (k : Rule K)
    (obs : ∀ x, L (observation m x) = K (observation m x)) :
    ∀ a : R → ℕ, (∀ r, a r ≤ degree m r) → L (monoTerm a) = K (monoTerm a) := by
  intro a ha
  obtain ⟨w,h⟩ := recovery_expansion m left a ha
  rw [funext h,l w (observation m) (obs_continuous m), k w (observation m) (obs_continuous m)]
  exact sum_congr rfl fun x _ => congrArg (w x * ·) (obs x)

end

end ReticulationMoments.Proof
