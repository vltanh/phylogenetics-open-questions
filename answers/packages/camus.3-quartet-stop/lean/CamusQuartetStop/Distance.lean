module
public import CamusQuartetStop.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace CamusQuartetStop
open Finset Filter
open scoped Classical


theorem overlap {Ω : Type*} [Fintype Ω] (p r : Ω → ℝ) (hp : isLaw p) (hr : isLaw r) :
    ∑ i, min (p i) (r i) = 1 - totalVariation p r := by
  have term (i : Ω) : |p i - r i| = p i + r i - 2 * min (p i) (r i) := by
    rcases le_total (p i) (r i) with h|h
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  simp_rw [totalVariation,term]
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,hp.2,hr.2]
  ring

theorem normalized {Ω : Type*} [Fintype Ω] (ℓ : ℕ) (p : Ω → ℝ)
    (hp : isLaw p) : isLaw (productLaw ℓ p) := by
  refine ⟨fun x => prod_nonneg (fun i _ => hp.1 (x i)), ?_⟩
  unfold productLaw
  rw [← Fintype.prod_sum (κ := fun _ : Fin ℓ => Ω) (fun _ => p)]
  simp [hp.2]

theorem productsTV {Ω : Type*} [Fintype Ω] (p r : Ω → ℝ) (hp : isLaw p) (hr : isLaw r)
    (ℓ : ℕ) : totalVariation (productLaw ℓ p) (productLaw ℓ r) ≤
      1 - (1 - totalVariation p r)^ℓ := by
  have h : (1 - totalVariation p r)^ℓ ≤ 1 - totalVariation (productLaw ℓ p) (productLaw ℓ r) := by
    rw [← overlap _ _ (normalized _ _ hp) (normalized _ _ hr),← overlap _ _ hp hr]
    let s (i : Ω) := min (p i) (r i)
    have n (i : Ω) : 0 ≤ s i := le_min (hp.1 i) (hr.1 i)
    calc
      _ = ∑ x : Fin ℓ → Ω, ∏ j, s (x j) := by
        rw [← Fintype.prod_sum (κ := fun _ : Fin ℓ => Ω) (fun _ => s)]
        simp [s]
      _ ≤ _ := by
        apply sum_le_sum
        intro x _
        exact le_min (prod_le_prod₀ (fun j _ => n (x j)) (fun _ _ => min_le_left _ _))
          (prod_le_prod₀ (fun j _ => n (x j)) (fun _ _ => min_le_right _ _))
  linarith

theorem weightedTV {Ω : Type*} [Fintype Ω] (base altered : Ω → ℝ)
    (hbase : isLaw base) (halt : isLaw altered) (w : ℝ)
    (hw : 0 ≤ w ∧ w ≤ 1) (ℓ : ℕ) :
    totalVariation (productLaw ℓ (fun i => (1-w) * base i + w * altered i)) (productLaw ℓ base)
      ≤ 1 - (1 - w * totalVariation altered base)^ℓ := by
  let p (i : Ω) := (1-w)*base i + w*altered i
  have hp : isLaw p := by
    refine ⟨fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr hw.2) (hbase.1 i))
      (mul_nonneg hw.1 (halt.1 i)), ?_⟩
    simp [p,sum_add_distrib, ← mul_sum,hbase.2,halt.2]
  have law : totalVariation p base = w * totalVariation altered base := by
    have h (i : Ω) : p i - base i = w * (altered i - base i) := by unfold p; ring
    simp_rw [totalVariation,h,abs_mul,abs_of_nonneg hw.1,← mul_sum]
    ring
  rw [← law]
  exact productsTV _ _ hp hbase ℓ

theorem rare_reticulation {Ω : Type*} [Fintype Ω] (base altered : Ω → ℝ)
    (hbase : isLaw base) (halt : isLaw altered) («λ» : ℝ)
    («hλ» : 0 ≤ «λ» ∧ «λ» ≤ 1) (ℓ : ℕ) :
    totalVariation
      (productLaw ℓ (fun ω => (1-«λ») * base ω + «λ» * altered ω))
      (productLaw ℓ base) ≤ 1 - (1 - «λ»)^ℓ := by
  apply le_trans (weightedTV _ _ hbase halt «λ» «hλ» ℓ)
  have h : totalVariation altered base ≤ 1 := by
    have hh := sum_nonneg (s := univ) (fun i _ => le_min (halt.1 i) (hbase.1 i))
    rw [overlap _ _ halt hbase] at hh
    linarith
  have h₁ := mul_le_mul_of_nonneg_left h «hλ».1
  have h₂ : 0 ≤ 1 - «λ» := sub_nonneg.mpr «hλ».2
  linarith [pow_le_pow_left₀ h₂ (show 1 - «λ» ≤ 1 - «λ» * totalVariation altered base by
    linarith) ℓ]


theorem testLimit {Ω : Type*} [Fintype Ω] (base altered : Ω → ℝ)
    (hbase : isLaw base) (halt : isLaw altered) (w : ℝ)
    (hw : 0 ≤ w ∧ w ≤ 1) (ℓ : ℕ) (test : (Fin ℓ → Ω) → ℝ)
    (ht : ∀ x, 0 ≤ test x ∧ test x ≤ 1) :
    (1 - w * totalVariation altered base)^ℓ ≤
      (∑ x, productLaw ℓ base x * test x) +
      (∑ x, productLaw ℓ (fun i => (1-w) * base i + w * altered i) x * (1 - test x)) := by
  let p (i : Ω) := (1-w)*base i + w*altered i
  have hp : isLaw p := by
    refine ⟨fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr hw.2) (hbase.1 i))
      (mul_nonneg hw.1 (halt.1 i)), ?_⟩
    simp [p,sum_add_distrib, ← mul_sum,hbase.2,halt.2]
  have bd : (1 - w * totalVariation altered base)^ℓ ≤
      1 - totalVariation (productLaw ℓ p) (productLaw ℓ base) := by
    unfold p
    linarith only [weightedTV _ _ hbase halt w hw ℓ]
  rw [← overlap _ _ (normalized _ _ hp) (normalized _ _ hbase)] at bd
  rw [← sum_add_distrib]
  refine bd.trans (sum_le_sum fun x _ => ?_)
  let m := min (productLaw ℓ p x) (productLaw ℓ base x)
  change m ≤ productLaw ℓ base x * test x + productLaw ℓ p x * (1 - test x)
  have a : m ≤ productLaw ℓ base x := min_le_right _ _
  have b : m ≤ productLaw ℓ p x := min_le_left _ _
  linarith only [mul_le_mul_of_nonneg_right a (ht x).1,
    mul_le_mul_of_nonneg_right b (sub_nonneg.mpr (ht x).2)]

end CamusQuartetStop
