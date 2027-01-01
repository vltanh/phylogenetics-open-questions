module

public import CriticalCensus.Defs

@[expose] public noncomputable section

namespace CriticalCensus

private theorem rotate_forms {d : ℕ} (W : Channel d) (u v : Vec d) (z : ℂ) (hz : ‖z‖ = 1) :
    form W (z.re • u - z.im • v) + form W (z.re • v + z.im • u) =
      form W u + form W v := by
  calc
    _ = Complex.normSq z * (form W u + form W v) := by
      simp only [form, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul,
        sub_dotProduct, add_dotProduct, dotProduct_sub, dotProduct_add,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, Complex.normSq_apply]
      ring
    _ = _ := by rw [Complex.normSq_eq_norm_sq, hz, one_pow, one_mul]

private theorem power_parts {d : ℕ} {B : Channel d} {z : ℂ} {w : Fin d → ℂ}
    (hw : Module.End.HasEigenvector (B.map Complex.ofReal).toLin' z w) (n : ℕ) :
    let u := fun i => (w i).re
    let v := fun i => (w i).im
    (B ^ n).mulVec u = (z ^ n).re • u - (z ^ n).im • v ∧
    (B ^ n).mulVec v = (z ^ n).re • v + (z ^ n).im • u := by
  intro u v
  have h := hw.pow_apply n
  rw [← Matrix.toLin'_pow, Matrix.toLin'_apply] at h
  change (B.map Complex.ofRealHom ^ n).mulVec w = _ at h
  rw [← Matrix.map_pow] at h
  constructor
  · funext i
    simpa only [u, v, Matrix.mulVec, dotProduct, Complex.re_sum, Matrix.map_apply,
      Complex.ofRealHom_eq_coe, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      using congrArg Complex.re (congrFun h i)
  · funext i
    simpa only [u, v, Matrix.mulVec, dotProduct, Complex.im_sum, Matrix.map_apply,
      Complex.ofRealHom_eq_coe, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      using congrArg Complex.im (congrFun h i)

theorem critical_mode {d : ℕ} (B W : Channel d) (he : Critical B) :
    ∃ (a : Fin d) (u v : Vec d) (c : ℝ), 0 < c ∧ ∀ n : ℕ,
      ((B ^ n).mulVec u a)^2 + ((B ^ n).mulVec v a)^2 = c ∧
      energy B W n u + energy B W n v = n * (form W u + form W v) := by
  obtain ⟨z, hz, hz'⟩ := he
  rw [← Matrix.spectrum_toLin'] at hz
  obtain ⟨w, hw⟩ := (Module.End.HasEigenvalue.of_mem_spectrum hz).exists_hasEigenvector
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hw.2
  let u : Vec d := fun i => (w i).re
  let v : Vec d := fun i => (w i).im
  refine ⟨a, u, v, Complex.normSq (w a), Complex.normSq_pos.mpr ha, ?_⟩
  have hzpow (n : ℕ) : ‖z ^ n‖ = 1 := by rw [norm_pow, hz', one_pow]
  intro n
  constructor
  · obtain ⟨hu, hv⟩ := power_parts hw n
    rw [hu, hv]
    calc
      _ = Complex.normSq (z ^ n) * Complex.normSq (w a) := by
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.normSq_apply]
        ring
      _ = _ := by rw [Complex.normSq_eq_norm_sq, hzpow, one_pow, one_mul]
  · unfold energy
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _j ∈ Finset.range n, (form W u + form W v) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        obtain ⟨hu, hv⟩ := power_parts hw j
        rw [hu, hv]
        exact rotate_forms W u v (z ^ j) (hzpow j)
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end CriticalCensus
