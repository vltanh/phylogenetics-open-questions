module
public import CavenderQuartet.Score
import Mathlib.Tactic
@[expose] public noncomputable section
namespace CavenderQuartet
open Finset
open scoped Classical


open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

lemma exp_bound (p : Law) (hp : isLaw p) (i : Fin 7) (t : ℝ) :
    (∑ x, p x * Real.exp (t * (signProducts x i - moments p i) - t^2)) ≤
      Real.exp (-(t^2 / 2)) := by
  let : MeasurableSpace Pattern := ⊤
  let : MeasurableSingletonClass Pattern := ⟨fun _ => trivial⟩
  let law : PMF Pattern := PMF.ofFintype (fun x => ENNReal.ofReal (p x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hp.1 x), hp.2]
    simp)
  let mu := law.toMeasure
  have : IsProbabilityMeasure mu := inferInstanceAs (IsProbabilityMeasure law.toMeasure)
  let f := fun x => signProducts x i
  have hmean : (∫ x, f x ∂mu) = moments p i := by
    rw [PMF.integral_eq_sum]
    simp only [law,PMF.ofFintype_apply,ENNReal.toReal_ofReal (hp.1 _),smul_eq_mul]
    rfl
  have hb : ∀ᵐ x ∂mu, f x ∈ Set.Icc (-1 : ℝ) 1 := ae_of_all _ (fun x => sign_parity x i)
  have hg := hasSubgaussianMGF_of_mem_Icc
    (X := f) (μ := mu) (a := -1) (b := 1) (measurable_of_finite f).aemeasurable hb
  have h := hg.mgf_le t
  rw [mgf,PMF.integral_eq_sum] at h
  simp only [law,PMF.ofFintype_apply,ENNReal.toReal_ofReal (hp.1 _),smul_eq_mul,hmean] at h
  have hnorm : (↑((‖(1 : ℝ) - -1‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = 1 := by
    norm_num [Real.norm_eq_abs]
  rw [hnorm,one_mul] at h
  simp only [sub_eq_add_neg (t * _) _, Real.exp_add, ← mul_assoc, ← Finset.sum_mul]
  apply (mul_le_mul_of_nonneg_right h (Real.exp_nonneg (-(t^2)))).trans
  rw [← Real.exp_add]
  exact le_of_eq (congrArg _ (by ring))

def expo {n : ℕ} (L : Fin n → Law) (i : Fin 7) (t : ℝ) (x : Fin n → Pattern) :=
  ∏ j, L j (x j) * Real.exp (t * (signProducts (x j) i - moments (L j) i) - t^2)

lemma expo_pos {n : ℕ} {L : Fin n → Law} (hL : ∀ k, isLaw (L k)) (i : Fin 7) (t : ℝ)
    (x : Fin n → Pattern) : 0 ≤ expo L i t x :=
  prod_nonneg fun j _ => mul_nonneg ((hL j).1 _) (Real.exp_nonneg _)

lemma expo_sum {n : ℕ} {L : Fin n → Law} (hL : ∀ k, isLaw (L k)) (i : Fin 7) (t : ℝ) :
    (∑ x, expo L i t x) ≤ Real.exp (-(n:ℝ)*t^2 / 2) := by
  unfold expo
  rw [← Fintype.prod_sum (fun (j : Fin n) (x : Pattern) =>
    L j x * Real.exp (t * (signProducts x i - moments (L j) i) - t^2))]
  apply (Finset.prod_le_prod₀ _ (fun j _ => exp_bound (L j) (hL j) i t)).trans
  · rw [prod_const,card_univ,Fintype.card_fin,← Real.exp_natCast_mul]
    exact le_of_eq (congrArg _ (by ring))
  · exact fun j _ => sum_nonneg fun x _ => mul_nonneg ((hL j).1 _) (Real.exp_nonneg _)

lemma expo_ge {n : ℕ} (hn : 0 < n) {L : Fin n → Law} (hL : ∀ k, isLaw (L k)) (i : Fin 7)
    (t : ℝ) (x : Fin n → Pattern) (h : t^2 ≤ t*(empiricalMoments x i - averageMoments L i)) :
    (∏ j, L j (x j)) ≤ expo L i t x := by
  unfold expo
  rw [prod_mul_distrib, ← Real.exp_sum]
  apply le_mul_of_one_le_right (prod_nonneg (fun j _ => (hL j).1 _))
  rw [Real.one_le_exp_iff,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold empiricalMoments averageMoments at h
  rw [← sub_div,← mul_div_assoc,le_div_iff₀ (by positivity)] at h
  linarith

end CavenderQuartet
