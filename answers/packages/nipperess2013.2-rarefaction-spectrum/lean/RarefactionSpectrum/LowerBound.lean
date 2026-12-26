import RarefactionSpectrum.Sampling
import RarefactionSpectrum.Inversion

namespace RarefactionSpectrum
open Finset

/-- The linear dimension obstruction remains true inside the strictly positive orthant. -/
theorem positive_linear_collision (h M : ℕ) (hM : M < h)
    (F : (Fin h → ℝ) →ₗ[ℝ] (Fin M → ℝ)) :
    ∃ u v : Fin h → ℝ, (∀ i, 0 < u i) ∧ (∀ i, 0 < v i) ∧ u ≠ v ∧ F u = F v := by
  have hnot : ¬Function.Injective F := by
    intro hi
    have hdim := LinearMap.finrank_le_finrank_of_injective hi
    have hle : h ≤ M := by simpa using hdim
    omega
  obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp hnot
  let p : Fin h → ℝ := fun i => 1 + |a i| + |b i|
  refine ⟨p+a, p+b, ?_, ?_, ?_, ?_⟩
  · intro i
    have ha := neg_abs_le (a i)
    have hb := abs_nonneg (b i)
    change 0 < (1 + |a i| + |b i|) + a i
    linarith
  · intro i
    have ha := abs_nonneg (a i)
    have hb := neg_abs_le (b i)
    change 0 < (1 + |a i| + |b i|) + b i
    linarith
  · intro he
    apply hne
    exact add_left_cancel he
  · rw [map_add, map_add, hab]

/-- Theorem 6: no choice of fewer than h sample depths identifies all positive spectra. -/
theorem insufficient_depths (N h M : ℕ) (hM : M < h) (depth : Fin M → ℕ) :
    ∃ u v : Fin h → ℝ, (∀ i, 0 < u i) ∧ (∀ i, 0 < v i) ∧ u ≠ v ∧
      observe N h M depth u = observe N h M depth v := by
  exact positive_linear_collision h M hM (observe N h M depth)

theorem observe_eq_curve (N h M : ℕ) (depth : Fin M → ℕ)
    (w : Fin h → ℝ) (j : Fin M) :
    observe N h M depth w j = unrootedCurve N h (extend h w) (depth j) := by
  change (∑ i : Fin h, w i * unrootedKernel N (i.val+1) (depth j)) = _
  unfold unrootedCurve
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i hi
  simp [extend, i.isLt]

/-- Theorem 6's obstruction is attained by actual without-replacement samples on a fixed path. -/
theorem marked_path_collision (N h M : ℕ) (hhalf : 2*h ≤ N) (hM : M < h)
    (depth : Fin M → ℕ) (hdepth : ∀ j, 0 < depth j ∧ depth j ≤ N) :
    ∃ u v : Fin h → ℝ, (∀ i, 0 < u i) ∧ (∀ i, 0 < v i) ∧ u ≠ v ∧
      ∀ j, sampleMean (range N) (depth j)
        (unrootedPD (range N) (range h) (fun c => range (c+1)) (extend h u)) =
        sampleMean (range N) (depth j)
        (unrootedPD (range N) (range h) (fun c => range (c+1)) (extend h v)) := by
  obtain ⟨u, v, hu, hv, hne, he⟩ := insufficient_depths N h M hM depth
  refine ⟨u, v, hu, hv, hne, ?_⟩
  intro j
  rw [marked_path_curve N h (extend h u) (by omega) (depth j) (hdepth j).1 (hdepth j).2,
    marked_path_curve N h (extend h v) (by omega) (depth j) (hdepth j).1 (hdepth j).2]
  rw [← observe_eq_curve N h M depth u j, ← observe_eq_curve N h M depth v j]
  exact congrFun he j

end RarefactionSpectrum
