module

public import GTRQuarnets.Observation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace GTRQuarnets

variable {X : Type} [Fintype X] {d : ℕ}
  {pi : X → ℝ} {phi : Mode d → X → ℝ}

theorem spectral_action (pi : X → ℝ) (phi : Mode d → X → ℝ) (a : Spectrum d)
    (g : X → ℝ) (x : X) :
    act (kernel pi phi a) g x = ∑ i, phi i x * a i * coeff pi phi g i := by
  simp only [act, kernel, coeff, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem act_mode (h : stationaryBasis pi phi) (a : Spectrum d) (i : Mode d) (x : X) :
    act (kernel pi phi a) (phi i) x = a i * phi i x := by
  rw [spectral_action]
  simp [coeff, h.2.2.2.1, mul_ite, mul_comm (phi i x) (a i)]

theorem row_total (h : stationaryBasis pi phi) (a : Arm d) (x : X) :
    ∑ y, kernel pi phi a.val x y = 1 := by
  simpa [act, h.2.2.1, a.unit] using act_mode h a.val 0 x

omit [Fintype X] in
theorem kernel_balance (pi : X → ℝ) (phi : Mode d → X → ℝ) (a : Spectrum d) (x y : X) :
    pi x * kernel pi phi a x y = pi y * kernel pi phi a y x := by
  simp only [kernel, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem kernel_comp (h : stationaryBasis pi phi) (a b : Arm d) (x y : X) :
    ∑ z, kernel pi phi a.val x z * kernel pi phi b.val z y =
      kernel pi phi (a.comp b).val x y := by
  conv_lhs => enter [2,z,2]; unfold kernel
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have eq : ∑ z, kernel pi phi a.val x z * phi i z = a.val i * phi i x := act_mode h a.val i x
  simp only [← mul_assoc, ← Finset.sum_mul, eq, Arm.comp]
  ring

omit [Fintype X] in
theorem kernel_mix (pi : X → ℝ) (phi : Mode d → X → ℝ) (a b : Arm d)
    {w : ℝ} (lo : 0 < w) (hi : w < 1) (x y : X) :
    w * kernel pi phi a.val x y + (1 - w) * kernel pi phi b.val x y =
      kernel pi phi (a.mix b w lo hi).val x y := by
  simp only [kernel, Finset.mul_sum, ← Finset.sum_add_distrib, Arm.mix]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem coeff_act (h : stationaryBasis pi phi) (a : Spectrum d) (g : X → ℝ) (i : Mode d) :
    coeff pi phi (act (kernel pi phi a) g) i = a i * coeff pi phi g i := by
  simp only [coeff, act, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [show a i * (pi y * g y * phi i y) = pi y * g y * (a i * phi i y) by ring,
    ← act_mode h a i y, act, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [← mul_assoc, kernel_balance]
  ring

theorem eigen_support (h : stationaryBasis pi phi) (a : Spectrum d) (g : X → ℝ) (c : ℝ)
    (eig : ∀ x, act (kernel pi phi a) g x = c * g x) {i : Mode d}
    (nz : coeff pi phi g i ≠ 0) : a i = c := by
  have eq := coeff_act h a g i
  rw [funext eig] at eq
  have e : coeff pi phi (fun x => c * g x) i = c * coeff pi phi g i := by
    simp only [coeff, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [e] at eq
  exact mul_right_cancel₀ nz eq.symm

theorem eigen_lift (h : stationaryBasis pi phi) (a : Spectrum d) (g : X → ℝ) (c : ℝ)
    (go : ∀ i, coeff pi phi g i ≠ 0 → a i = c) (x : X) :
    act (kernel pi phi a) g x = c * g x := by
  rw [spectral_action, h.2.2.2.2 g x, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change phi i x * a i * coeff pi phi g i = c * (coeff pi phi g i * phi i x)
  by_cases hi : coeff pi phi g i = 0
  · rw [hi]
    ring
  · rw [go i hi]
    ring

/-- A full stationary eigenbasis determines all entries of a transition. -/
theorem recover_kernel (h : stationaryBasis pi phi) (K : X → X → ℝ) (a : Spectrum d)
    (eig : ∀ i x, act K (phi i) x = a i * phi i x) : K = kernel pi phi a := by
  classical
  funext x y
  let e : X → ℝ := fun z => if y = z then 1 else 0
  have hz : act K e x = K x y := by simp [act, e, mul_ite]
  have hc (i : Mode d) : coeff pi phi e i = pi y * phi i y := by
    simp [coeff, e, mul_ite, ite_mul]
  rw [← hz, act]
  conv_lhs => enter [2,z,2]; rw [h.2.2.2.2 e z]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  change (∑ z, K x z * (coeff pi phi e i * phi i z)) = _
  rw [hc]
  have hg := eig i x
  unfold act at hg
  calc
    _ = (pi y * phi i y) * ∑ z, K x z * phi i z := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      ring
    _ = _ := by rw [hg]; ring

end GTRQuarnets
