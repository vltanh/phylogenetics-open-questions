module

public import LogDetAnomalies.Openness

@[expose] public section

namespace LogDetAnomalies
open Finset

theorem strict_average {I : Type*} [Fintype I] (w X Y : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (le : ∀ i, 0 < w i → X i ≤ Y i)
    (lt : ∃ i, 0 < w i ∧ X i < Y i) :
    ∑ i, w i * X i < ∑ i, w i * Y i := by
  obtain ⟨i,pos,h⟩ := lt
  refine sum_lt_sum ?_ ⟨i,mem_univ i,mul_lt_mul_of_pos_left h pos⟩
  intro j _
  rcases (hw j).eq_or_lt with z|p
  · simp [← z]
  exact mul_le_mul_of_nonneg_left (le j p) p.le

theorem diagonal_mass {H : Type*} [Fintype H] (p α : H → ℝ)
    (ha : ∀ h, α h ∈ Set.Icc (0:ℝ) 1) (t : H → Bool)
    (hp : ∀ h, 0 < profile (p h) (t h)) :
    0 < switchProb p α (fun h => (t h,t h)) := by
  apply prod_pos
  intro h _
  simp only [localLaw,↓reduceIte]
  rcases (ha h).1.eq_or_lt with z|pos
  · rw [← z]
    have := hp h
    positivity
  exact add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg (sub_nonneg.mpr (ha h).2)
    (hp h).le) (hp h).le) (mul_pos pos (hp h))

theorem two_comparisons {E H : Type*} [Fintype E] [Fintype H]
    (f g h : Parameters H E → ℝ)
    (cf : ∀ u, (∀ e, 0 < u.2 e) → ContinuousAt f u)
    (cg : ∀ u, (∀ e, 0 < u.2 e) → ContinuousAt g u)
    (ch : ∀ u, (∀ e, 0 < u.2 e) → ContinuousAt h u)
    (p : H → ℝ) (k : E → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) (hk : ∀ e, 0 < k e)
    (fg : f (p,k) < g (p,k)) (fh : f (p,k) < h (p,k))
    (μ : MeasureTheory.Measure (Parameters H E))
    (full : ∀ U : Set (Parameters H E), IsOpen U → U.Nonempty → U ⊆ domain H E → 0 < μ U) :
    0 < μ {u | u ∈ domain H E ∧ f u < g u ∧ f u < h u} := by
  simp only [← lt_min_iff]
  have cm (u) (hu : ∀ e, 0 < u.2 e) := (cg u hu).min (ch u hu)
  exact (supported_zone f (fun x => min (g x) (h x)) cf cm μ full).mp
    (interior_strict _ _ p k hp hk (cf _ hk) (cm _ hk) (lt_min fg fh))

end LogDetAnomalies
