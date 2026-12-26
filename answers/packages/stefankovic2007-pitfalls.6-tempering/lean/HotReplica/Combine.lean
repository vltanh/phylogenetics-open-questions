module
public import HotReplica.Bias
import Mathlib.Tactic
@[expose] public noncomputable section
namespace HotReplica
open MeasureTheory Set
open scoped Classical

theorem shrink {N : ℕ} {F : Type*} [Fintype F] {r : ℝ} (hr : r ≤ 1)
    (h : 14 * (N : ℝ) * r ≤ 1)
    (a b : F → Fin (7*N) → ℝ) (pos : ∀ i j, 0 ≤ a i j)
    (line : ∀ i j, (1-r)*a i j ≤ b i j) :
    (1 / 2 : ℝ) * (∑ i, ∏ j, a i j) ≤ ∑ i, ∏ j, b i j := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  calc
    _ ≤ (1-r)^(7*N) * ∏ j, a i j :=
      mul_le_mul_of_nonneg_right (volume hr h) (Finset.prod_nonneg fun j _ => pos i j)
    _ = ∏ j, (1-r)*a i j := by rw [Finset.prod_mul_distrib]; simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun j _ => mul_nonneg (sub_nonneg.mpr hr) (pos i j))
      (fun j _ => line i j)

theorem erasure {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (a : X → ℝ) {old e : ℝ}
    (he : 0 ≤ e) (ia : Integrable a P) (iq : Integrable a Q)
    (mono : ∀ᵐ x ∂P, a x ≤ old)
    (lower : ENNReal.ofReal e • Q ≤ P)
    (drop : (∫ x, a x ∂Q) ≤ old-1) :
    (∫ x, a x ∂P) ≤ old - e := by
  have z := integral_mono_measure lower (Filter.Eventually.mono mono fun x hx => sub_nonneg.mpr hx)
    ((integrable_const old).sub ia)
  change (∫ x, old - a x ∂(ENNReal.ofReal e • Q)) ≤ ∫ x, old - a x ∂P at z
  rw [integral_smul_measure, ENNReal.toReal_ofReal he, smul_eq_mul,
    integral_sub (integrable_const _) iq, integral_sub (integrable_const _) ia,
    integral_const, integral_const] at z
  simp only [probReal_univ, one_smul] at z
  nlinarith

theorem upper {X J V : Type*} [MeasurableSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (π μ ρ : Measure X) [IsProbabilityMeasure π] [IsFiniteMeasure μ] [IsFiniteMeasure ρ]
    (H : J → V →ₗ[ℝ] V) (B : V → V) (l : List J) {e M : ℝ}
    (non : 0 < l.length) (he : 0 < e)
    (decomp : ∀ i f, ‖H i f‖^2 + ‖f - H i f‖^2 = ‖f‖^2)
    (comm : ∀ i j f, H i (H j f) = H j (H i f))
    (erase : ∀ f, l.foldr (fun i x => H i x) f = 0)
    (res : ∀ i f, ‖B f - e • H i f‖ ≤ (1-e) * ‖f‖)
    (pos : 0 < M) (warm : μ ≤ ENNReal.ofReal M • π)
    (part : μ.real univ ≤ 1) (bad : ρ.real univ ≤ 1/8)
    (n : ℕ) (enough : Real.log (64*M) ≤ n * (e / (l.length : ℝ)))
    (v : V) (norm : ‖v‖ ≤ 1) (f : X → ℝ) (mf : Measurable f) (hf : ∀ x, |f x| ≤ 1)
    (model : (∫ x, (f x)^2 ∂π) = ‖(B^[n]) v‖^2) :
    |∫ x, f x ∂(μ + ρ)| ≤ 1/4 := by
  apply bias π μ ρ f mf hf pos.le warm part bad
  rw [model]
  have hr := rate H B l non he decomp comm erase res v norm n
  have ht : 64*M ≤ Real.exp (n * (e / (l.length : ℝ))) :=
    (Real.log_le_iff_le_exp (by positivity)).mp enough
  calc
    _ ≤ M * (Real.exp (-(n : ℝ) * (e / (2*l.length))))^2 := by gcongr
    _ = M / Real.exp (n * (e / (l.length : ℝ))) := by
      rw [sq, ← Real.exp_add, show -(n : ℝ) * (e / (2*l.length)) +
        -(n : ℝ) * (e / (2*l.length)) = -(n * (e / (l.length : ℝ))) by ring,
        Real.exp_neg, div_eq_mul_inv M]
    _ ≤ _ := (div_le_iff₀ (Real.exp_pos _)).mpr (by linarith)

end HotReplica
