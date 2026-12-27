module
public import CalibratedInduced.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace CalibratedInduced
open Finset Filter
open scoped Classical
open MeasureTheory ProbabilityTheory

private lemma tilted_mean {Ω : Type*} [Fintype Ω] (p Z : Ω → ℝ) (Γ R : ℝ)
    (hp : isLaw p) (hΓ : 0 < Γ) (hR : 0 < R) (hb : ∀ i, |Z i| ≤ R)
    (hm : Γ ≤ ∑ i, p i * Z i) :
    ∑ i, p i * Real.exp ((-Γ / R^2) * Z i) ≤ Real.exp (-(Γ^2) / (2 * R^2)) := by
  let : MeasurableSpace Ω := ⊤
  let : MeasurableSingletonClass Ω := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  let P := PMF.ofFintype (fun i => ENNReal.ofReal (p i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp.1 i), hp.2, ENNReal.ofReal_one])
  have law (X : Ω → ℝ) : ∫ i, X i ∂P.toMeasure = ∑ i, p i * X i := by
    rw [P.integral_eq_sum]
    exact sum_congr rfl fun i _ => by
      simp only [P, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hp.1 i), smul_eq_mul]
  let t := -Γ / R^2
  have ht : t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hΓ.le) (sq_nonneg R)
  have bound := (hasSubgaussianMGF_of_mem_Icc (μ := P.toMeasure) (a := -R) (b := R)
    (measurable_of_finite Z).aemeasurable
    (Eventually.of_forall fun i => Set.mem_Icc.mpr (abs_le.mp (hb i)))).mgf_le t
  rw [mgf, law, law] at bound
  have norm : ((‖R - -R‖₊ / 2 : NNReal) : ℝ) = R := by
    rw [NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_ofNat,
      abs_of_pos (by linarith)]
    ring
  rw [NNReal.coe_pow, norm] at bound
  let m := ∑ i, p i * Z i
  calc
    _ = Real.exp (t*m) * ∑ i, p i * Real.exp (t*(Z i - m)) := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_left_comm _ (p i), ← Real.exp_add]
      congr 2
      unfold t
      ring
    _ ≤ Real.exp (t*m) * Real.exp (R^2 * t^2 / 2) :=
      mul_le_mul_of_nonneg_left bound (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add, Real.exp_le_exp]
      refine (add_le_add_left (mul_le_mul_of_nonpos_left hm ht) _).trans_eq ?_
      unfold t
      field_simp
      ring

theorem finite_sample
    {Ω Candidate : Type*} [Fintype Ω] [Fintype Candidate]
    (law : Ω → ℝ) (hlaw : isLaw law) (score : Candidate → Ω → ℝ)
    (truth : Candidate) (L : ℕ) (Γ R : ℝ) (hΓ : 0 < Γ) (hR : 0 < R)
    (hbound : ∀ c ω, |score c ω - score truth ω| ≤ R)
    (hgap : ∀ c, c ≠ truth → Γ ≤ ∑ ω, law ω * (score c ω - score truth ω)) :
    errorMass law score truth L ≤
      ((Fintype.card Candidate : ℝ)-1) * Real.exp (-(L : ℝ) * Γ^2 / (2*R^2)) := by
  let t := -Γ / R^2
  have ht : t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hΓ.le) (sq_nonneg R)
  let w (c : Candidate) (x : Ω) :=
    law x * Real.exp (t * (score c x - score truth x))
  let W (s : Fin L → Ω) (c : Candidate) := ∏ j, w c (s j)
  have nn (c x) : 0 ≤ w c x := mul_nonneg (hlaw.1 x) (Real.exp_pos _).le
  have nnW (s c) : 0 ≤ W s c := prod_nonneg fun j _ => nn c (s j)
  have tail (c : Candidate) (hc : c ≠ truth) :
      ∑ s, W s c ≤ Real.exp (-(L : ℝ) * Γ^2 / (2 * R^2)) := by
    have bound : ∑ x, w c x ≤ Real.exp (-(Γ^2) / (2 * R^2)) :=
      tilted_mean law (fun x => score c x - score truth x) Γ R hlaw hΓ hR
        (hbound c) (hgap c hc)
    unfold W
    rw [← Fintype.prod_sum (κ := fun _ : Fin L => Ω) (fun _ => w c), prod_const,
      card_univ, Fintype.card_fin]
    refine (pow_le_pow_left₀ (sum_nonneg fun x _ => nn c x) bound L).trans_eq ?_
    rw [← Real.exp_natCast_mul]
    congr 1
    ring
  unfold errorMass
  calc
    _ ≤ ∑ s, ∑ c ∈ univ.erase truth, W s c := by
      refine sum_le_sum fun s _ => ?_
      split
      · next h =>
        obtain ⟨c,hc,hscore⟩ := h
        refine le_trans ?_ (single_le_sum (fun i _ => nnW s i)
          (mem_erase.mpr ⟨hc,mem_univ c⟩))
        unfold W w
        rw [prod_mul_distrib, ← Real.exp_sum, ← mul_sum, sum_sub_distrib]
        apply le_mul_of_one_le_right (prod_nonneg fun j _ => hlaw.1 (s j))
        exact Real.one_le_exp_iff.mpr (mul_nonneg_of_nonpos_of_nonpos ht (sub_nonpos.mpr hscore))
      · exact sum_nonneg fun i _ => nnW s i
    _ ≤ ∑ _ ∈ univ.erase truth, Real.exp (-(L : ℝ) * Γ^2 / (2 * R^2)) := by
      rw [sum_comm]
      exact sum_le_sum fun c hc => tail c (mem_erase.mp hc).1
    _ = _ := by
      have pos : 1 ≤ Fintype.card Candidate := Fintype.card_pos_iff.mpr ⟨truth⟩
      rw [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ _), card_univ,
        Nat.cast_sub pos, Nat.cast_one]

end CalibratedInduced
