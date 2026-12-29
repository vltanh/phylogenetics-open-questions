module
public import MixtureRisk.Generating
public import MixtureRisk.Smooth
public import MixtureRisk.Rates
import Mathlib.Tactic
@[expose] public noncomputable section
namespace MixtureRisk
open Finset
open scoped Classical

variable {I X : Type} [Fintype I] [Fintype X] [Nonempty X]

omit [Nonempty X] in
theorem change_split (m n δ s : ℝ) (x : X × X × X × X) :
    smooth m n δ s x = quartet (1-s) (1-s) m n (1-δ)
      (x.1,x.2.2.1,x.2.1,x.2.2.2) := by
  unfold smooth quartet
  apply sum_congr rfl
  intro y _
  have eq (z : X) : K (1-δ) y z = δ/q X + if y=z then (1-δ) else 0 := by
    simp [K]
  simp only [eq,wrong,model,switched,base]
  let A := K (1-s) y x.1 * K (1-s) y x.2.2.1
  let f := fun z : X => K m z x.2.1 * K n z x.2.2.2
  have h (z : X) :
      A * (δ/q X + if y=z then (1-δ) else 0)*K m z x.2.1*K n z x.2.2.2 / q X =
        (A*δ/q X/q X)*f z + (if y=z then A*(1-δ)*f z / q X else 0) := by
    by_cases e : y=z <;> simp [e,A,f] <;> ring
  change _ = ∑ z : X, A * (δ/q X + if y=z then (1-δ) else 0)*K m z x.2.1*K n z x.2.2.2 / q X
  simp only [h,sum_add_distrib,← mul_sum,sum_ite_eq,mem_univ,ite_true]
  unfold A f
  ring

theorem mixed_law (X : Type) [Fintype X] [Nonempty X]
    (w a b c d e : I → ℝ) (hw : law w)
    (ha : ∀ i, a i ∈ Set.Icc (0:ℝ) 1) (hb : ∀ i, b i ∈ Set.Icc (0:ℝ) 1)
    (hc : ∀ i, c i ∈ Set.Icc (0:ℝ) 1) (hd : ∀ i, d i ∈ Set.Icc (0:ℝ) 1)
    (he : ∀ i, e i ∈ Set.Icc (0:ℝ) 1) : law (generated (X := X) w a b c d e) := by
  have lawQ (i : I) := quartet_mass X _ _ _ _ _ (ha i) (hb i) (hc i) (hd i) (he i)
  refine ⟨fun x => sum_nonneg fun i _ => mul_nonneg (hw.1 i) ((lawQ i).1 x),?_⟩
  unfold generated mean
  rw [sum_comm]
  simp only [← mul_sum, fun i => (lawQ i).2, mul_one, hw.2]

omit [Fintype I] in
theorem bounds (R : I → ℝ) (hr : ∀ i, 0 ≤ R i) (x : ℝ) (hx : 0 ≤ x) :
    ∀ i, attenuation R x i ∈ Set.Icc (0:ℝ) 1 := by
  intro i
  exact ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hr i)) hx)⟩

omit [Fintype I] in
theorem short_edges (R : I → ℝ) (M a c e : ℝ) (hM : ∀ i, R i ≤ M)
    (length : 0 ≤ a+c+e) (i : I) :
    Real.exp (-M*(a+c+e)) ≤ attenuation R a i * attenuation R c i * attenuation R e i := by
  unfold attenuation
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right (hM i) length]

end MixtureRisk
