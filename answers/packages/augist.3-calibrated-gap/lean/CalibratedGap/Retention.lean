module

public import CalibratedGap.Posterior
public import CalibratedGap.Power

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset

namespace CalibratedGap

variable {Ω G : Type} [Fintype Ω] [Fintype G]

/-- `thm:retention` The average true-label retention under posterior resampling dominates its reference prior mass. -/
theorem retention (q : G → ℝ) (A : G → Ω → ℝ) (P : Ω → G → ℝ)
    (hq : Law q) (hA : ∀ g, Law (A g))
    (h : ∀ w g, marginal q A w * P w g = q g * A g w)
    (g : G) (hg : 0 < q g) : q g ≤ marginal (A g) P g := by
  let m := marginal q A
  have hm : Law m := lawMarginal _ _ hq hA
  have he : (∑ w, m w * (P w g - q g)^2) =
      q g * marginal (A g) P g - q g * q g := by
    have hh (w) : m w * (P w g - q g)^2 =
        q g * (A g w * P w g) - (q g * A g w) * (2*q g) + m w * (q g)^2 := by
      have hm' : m w * P w g = q g * A g w := h w g
      linear_combination (P w g - 2*q g) * hm'
    simp only [hh,sum_add_distrib,sum_sub_distrib, ← sum_mul, ← mul_sum,hm.2,
      (hA g).2,marginal]
    ring
  have hn : 0 ≤ ∑ w, m w * (P w g - q g)^2 :=
    sum_nonneg fun w _ => mul_nonneg (hm.1 w) (sq_nonneg _)
  rw [he] at hn
  exact le_of_mul_le_mul_left (sub_nonneg.mp hn) hg

/-- `thm:retention` Under a uniform analysis prior each null singleton retains label zero with probability at least one third. -/
theorem tripleRetain (A : Fin 3 → Ω → ℝ) (P : Ω → Fin 3 → ℝ)
    (hA : ∀ j, Law (A j)) (hP : ∀ w, Law (P w))
    (h : ∀ w j, marginal (uniform (Fin 3)) A w * P w j = uniform (Fin 3) j * A j w)
    (δ : ℝ) (hd : δ ∈ Set.Icc (0:ℝ) 1) :
    let K := fun j => marginal (A j) P
    let p := marginal (species 0 δ) K
    1/3 ≤ p 0 ∧ (K 0 1 = K 0 2 → p 1 ≤ 1/3 ∧ p 2 ≤ 1/3) := by
  let K := fun j => marginal (A j) P
  have hu : Law (uniform (Fin 3)) := lawUniform (by simp)
  have hk (j) : Law (K j) := lawMarginal _ _ (hA j) hP
  have he (j) : (∑ k, K k j) = 1 := by
    have he : (∑ k, uniform (Fin 3) k * K k j) = uniform (Fin 3) j :=
      congrFun (kernelStationary _ _ _ hA h) j
    rw [uniformScale] at he
    norm_num [uniform] at he
    linarith
  have h0 : (1:ℝ)/3 ≤ K 0 0 := by
    simpa [uniform,one_div,K] using retention _ _ _ hu hA h 0 (by norm_num [uniform])
  have hn := (hk 0).2
  rw [Fin.sum_univ_three] at hn
  have e (j) : marginal (species 0 δ) K j = (1-δ)/3 + δ * K 0 j := by
    simp only [marginal,species,add_mul,sum_add_distrib,← mul_sum,he,mul_one,ite_mul,
      zero_mul,sum_ite_eq',mem_univ,↓reduceIte]
  constructor
  · rw [e]
    nlinarith [hd.1]
  · intro hs
    change K 0 1 = K 0 2 at hs
    rw [e,e]
    have h1 : K 0 1 ≤ 1/3 := by linarith
    rw [← hs]
    constructor <;> nlinarith [hd.1]

variable {L : ℕ}

lemma lessAlternatives (p : Fin 3 → ℝ) (hp : Law p)
    (h1 : p 1 ≤ 1/3) (h2 : p 2 ≤ 1/3) (F : Fin 3 → ℝ)
    (hf : ∀ j, F 0 ≤ F j) :
    ∑ j, p j * F j ≤ ∑ j, uniform (Fin 3) j * F j := by
  have he := hp.2
  rw [Fin.sum_univ_three] at he
  simp only [uniform,Fintype.card_fin,Nat.cast_ofNat,Fin.sum_univ_three]
  linear_combination F 0 * he + mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr (hf 1)) +
    mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr (hf 2))

/-- `thm:draw` Marginal upper bounds for the alternative labels suffice for uniform gap domination. -/
theorem starComparison (p : Fin L → Fin 3 → ℝ) (hp : ∀ i, Law (p i))
    (h : ∀ i, p i 1 ≤ 1/3 ∧ p i 2 ≤ 1/3)
    (F : ℤ → ℝ) (hf : Monotone F) :
    average (joint p) (fun w => F (tripleGap w)) ≤
      average (uniform (Fin L → Fin 3)) (fun w => F (tripleGap w)) := by
  rw [← sameUniform]
  apply compareProduct p (fun _ => uniform (Fin 3)) _ (fun i => (hp i).1)
    (fun _ => (lawUniform (by simp : 0 < Fintype.card (Fin 3))).1)
  intro i y
  exact lessAlternatives _ (hp i) (h i).1 (h i).2 _
    (fun j => hf (movingGap i y j))

lemma fewerErrors (p : Fin 3 → ℝ) (hp : Law p) (h : 1/3 ≤ p 0) (F : Fin 3 → ℝ)
    (hf : F 0 ≤ F 1) (he : F 1 = F 2) :
    ∑ j, p j * F j ≤ ∑ j, uniform (Fin 3) j * F j := by
  have ha := hp.2
  rw [Fin.sum_univ_three] at ha
  simp only [uniform,Fintype.card_fin,Nat.cast_ofNat,Fin.sum_univ_three,← he]
  linear_combination F 1 * ha + mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hf)

/-- `thm:draw` A retention bound alone gives an envelope using the raw mismatch count under a star. -/
theorem mismatchComparison (p : Fin L → Fin 3 → ℝ) (hp : ∀ i, Law (p i))
    (h : ∀ i, 1/3 ≤ p i 0) (F : ℤ → ℝ) (hf : Monotone F) :
    average (joint p) (fun w => F (tripleGap w)) ≤
      average (uniform (Fin L → Fin 3)) (fun w => F (mismatchLoss w 0)) := by
  rw [← sameUniform]
  apply le_trans (b := average (joint p) (fun w => F (mismatchLoss w 0)))
  · apply sum_le_sum
    intro w _
    apply mul_le_mul_of_nonneg_left _ ((jointLaw _ hp).1 _)
    apply hf
    have hc (j : Fin 3) : countAt w j ≤ L := by
      simpa [countAt] using card_filter_le univ (fun i => w i = j)
    rw [mismatchCount]
    unfold tripleGap
    have h1 := hc 1
    have h2 := hc 2
    have h0 := hc 0
    omega
  · apply compareProduct p (fun _ => uniform (Fin 3)) _ (fun i => (hp i).1)
      (fun _ => (lawUniform (by simp : 0 < Fintype.card (Fin 3))).1)
    intro i y
    apply fewerErrors _ (hp i) (h i)
    · apply hf
      simp [mismatchCount,movingCount]
    · simp [mismatchCount,movingCount]

end CalibratedGap
