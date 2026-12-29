module

public import RareRoute.Inference

@[expose] public section

namespace RareRoute
open Finset Quartet

theorem dated_risk (d : ℝ) (hn : 0 ≤ d) (hu : d ≤ 1) (m : ℕ) :
    pairRisk (datingLeft d) (datingRight d) m = (1-d)^m / 2 := by
  let c : Fin 3 → ℝ := ![0,0,1-d]
  have hc : ∑ i, c i = 1-d := by simp [c, Fin.sum_univ_three]
  have hp (i) : 0 ≤ datingLeft d i := by
    fin_cases i <;> simp [datingLeft,hn,hu]
  have hq (i) : 0 ≤ datingRight d i := by
    fin_cases i <;> simp [datingRight,hn,hu]
  have eq (w : Fin m → Fin 3) :
      min (productMass (datingLeft d) w) (productMass (datingRight d) w) =
        productMass c w := by
    have h1 : 0 ≤ productMass (datingLeft d) w := prod_nonneg (fun i _ => hp _)
    have h2 : 0 ≤ productMass (datingRight d) w := prod_nonneg (fun i _ => hq _)
    by_cases h : ∀ j, w j = 2
    · simp [productMass,h,c,datingLeft,datingRight]
    · push Not at h
      obtain ⟨i, hi⟩ := h
      have hz (f : Fin 3 → ℝ) (hf : f (w i) = 0) : productMass f w = 0 :=
        prod_eq_zero (mem_univ i) hf
      by_cases ha : w i = 0
      · rw [hz (datingRight d) (by simp [ha,datingRight]), min_eq_right h1,
          hz c (by simp [c,ha])]
      · have hb : w i = 1 := by omega
        rw [hz (datingLeft d) (by simp [hb,datingLeft]), min_eq_left h2,
          hz c (by simp [c,hb])]
  simp only [pairRisk, optimalRisk, overlap, eq, productMass_total, hc]

theorem cherry_background (e : ℝ) (he : 0 ≤ e) (u : ℕ → ℝ)
    (h0 : u 0 ≤ 2) (hn : ∀ i, 0 ≤ u i) (step : ∀ i, u (i+1) ≤ 5/16 * u i)
    (k : ℕ) :
    2*e + e * (∑ i ∈ Finset.range k, (2:ℝ)^(i+1) * u (i+1)) ≤ 16*e/3 := by
  have pot (n : ℕ) :
      (∑ i ∈ range n, (2:ℝ)^(i+1) * u (i+1)) + 5/3 * (2:ℝ)^n * u n ≤ 10/3 := by
    induction n with
    | zero => simp; linarith
    | succ n ih =>
      rw [sum_range_succ, pow_succ]
      linarith [mul_le_mul_of_nonneg_left (step n) (by positivity : 0 ≤ (2:ℝ)^n)]
  have hu : (∑ i ∈ range k, (2:ℝ)^(i+1) * u (i+1)) ≤ 10/3 :=
    (le_add_of_nonneg_right (mul_nonneg (by positivity) (hn k))).trans (pot k)
  linarith [mul_le_mul_of_nonneg_left hu he]

theorem cherry_affinity (b d : ℝ) (hb : 0 ≤ b) (hd : 0 ≤ d) (hs : 2*b+d ≤ 1) :
    IsLaw (cherryLeft b d) ∧ IsLaw (cherryRight b d) ∧
    (1 - affinity (cherryLeft b d) (cherryRight b d)) *
      (Real.sqrt (b+d) + Real.sqrt b)^2 = d^2 ∧
    2*b+d ≤ (Real.sqrt (b+d) + Real.sqrt b)^2 ∧
    (Real.sqrt (b+d) + Real.sqrt b)^2 ≤ 2*(2*b+d) := by
  have hl : 0 ≤ 1-2*b-d := by linarith
  have law1 : IsLaw (cherryLeft b d) := by
    constructor
    · intro i
      fin_cases i <;> simp [cherryLeft,hl,hb,add_nonneg hb hd]
    · simp [Fin.sum_univ_three,cherryLeft]; ring
  have law2 : IsLaw (cherryRight b d) := by
    constructor
    · intro i
      fin_cases i <;> simp [cherryRight,hl,hb,add_nonneg hb hd]
    · simp [Fin.sum_univ_three,cherryRight]; ring
  refine ⟨law1,law2,?_⟩
  have h1 := Real.sq_sqrt (add_nonneg hb hd)
  have h2 := Real.sq_sqrt hb
  have loss : 1-affinity (cherryLeft b d) (cherryRight b d) =
      (Real.sqrt (b+d) - Real.sqrt b)^2 := by
    simp [affinity, Fin.sum_univ_three, cherryLeft, cherryRight]
    nlinarith [Real.sq_sqrt hl]
  rw [loss, ← mul_pow]
  refine ⟨?_,?_,?_⟩
  · rw [show (Real.sqrt (b+d) - Real.sqrt b) * (Real.sqrt (b+d) + Real.sqrt b) = d by
      nlinarith]
  · nlinarith [mul_nonneg (Real.sqrt_nonneg (b+d)) (Real.sqrt_nonneg b)]
  · nlinarith [sq_nonneg (Real.sqrt (b+d) - Real.sqrt b)]

end RareRoute
