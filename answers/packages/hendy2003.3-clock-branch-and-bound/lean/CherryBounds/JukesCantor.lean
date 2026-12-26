import CherryBounds.Model
import CherryBounds.Likelihood

namespace CherryBounds
noncomputable section
open Finset

theorem binomial_floor_maximum (a b : ℕ) (lower p : ℝ)
    (hl0 : 0 < lower) (hl1 : lower < 1) (hp0 : lower ≤ p) (hp1 : p ≤ 1) :
    p^a*(1-p)^b ≤ (clippedRate a b lower)^a*(1-clippedRate a b lower)^b := by
  by_cases hn : a+b=0
  · have ha : a=0 := by omega
    have hb : b=0 := by omega
    simp [ha,hb]
  have hN : 0 < (a:ℝ)+b := by exact_mod_cast Nat.pos_of_ne_zero hn
  by_cases hb : b=0
  · have ha : a ≠ 0 := by omega
    have haR : (a:ℝ) ≠ 0 := by exact_mod_cast ha
    have hc : clippedRate a b lower = 1 := by
      simp [clippedRate,hb,haR,max_eq_right (le_of_lt hl1)]
    rw [hc]
    simp only [hb,pow_zero,mul_one,one_pow]
    exact pow_le_one₀ (by linarith) hp1
  have hbR : 0 < (b:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hb
  have hfrac : (a:ℝ)/((a:ℝ)+b) < 1 := (div_lt_iff₀ hN).2 (by linarith)
  let c := clippedRate a b lower
  have hc0 : 0 < c := hl0.trans_le (le_max_left _ _)
  have hc1 : c < 1 := max_lt hl1 hfrac
  have h1c : 0 < 1-c := by linarith
  have hslope : ((a:ℝ)-((a:ℝ)+b)*c)*(p-c) ≤ 0 := by
    by_cases h : (a:ℝ)/((a:ℝ)+b) ≤ lower
    · have hc : c = lower := max_eq_left h
      rw [hc]
      have hnle := (div_le_iff₀ hN).1 h
      exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (by linarith)
    · have hc : c = (a:ℝ)/((a:ℝ)+b) := max_eq_right (le_of_lt (lt_of_not_ge h))
      have hz : (a:ℝ)-((a:ℝ)+b)*c = 0 := by
        rw [hc]
        field_simp
        <;> ring
      rw [hz,zero_mul]
  have hscore : (a:ℝ)*p/c+(b:ℝ)*(1-p)/(1-c) ≤ (a:ℝ)+b := by
    have hid : ((a:ℝ)*p/c+(b:ℝ)*(1-p)/(1-c)-((a:ℝ)+b))*(c*(1-c)) =
        ((a:ℝ)-((a:ℝ)+b)*c)*(p-c) := by
      field_simp [ne_of_gt hc0,ne_of_gt h1c]
      <;> ring
    have hd : 0 < c*(1-c) := mul_pos hc0 h1c
    nlinarith
  have hcert := likelihood_score_certificate
    (![a,b] : Fin 2 → ℕ) (![p,1-p] : Fin 2 → ℝ) (![c,1-c] : Fin 2 → ℝ)
    (by intro i; fin_cases i <;> simp <;> linarith)
    (by intro i; fin_cases i <;> simp <;> linarith)
    (by intro i hi; fin_cases i <;> simp <;> linarith)
    (by simpa [countTotal,Fin.sum_univ_two] using hscore)
  simpa [likelihood,Fin.prod_univ_two,c] using hcert

theorem equal_other_factorization {I : Type*} [Fintype I] [DecidableEq I]
    (n : I → ℕ) (root : I) (a b : ℝ) :
    likelihood n (fun i => if i=root then a else b) =
      a^(n root)*b^(otherCount n root) := by
  unfold likelihood
  rw [← mul_prod_erase univ (fun i => (if i=root then a else b)^n i) (mem_univ root)]
  simp only [if_pos rfl]
  congr 1
  calc
    _ = ∏ i ∈ univ.erase root, b^n i := by
      apply prod_congr rfl
      intro i hi
      rw [if_neg (mem_erase.1 hi).1]
    _ = _ := prod_pow_eq_pow_sum _ _ _

theorem jc_pair_form (θ : ℝ) (g : DNA) :
    pairMass (jcKernel θ) g =
      if g=0 then (1+3*θ^2)/4 else (1-θ^2)/4 := by
  have hu : (univ : Finset DNA) = {(0,0), (0,1), (1,0), (1,1)} := by decide
  have hcases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases g with ⟨x,y⟩
  rcases hcases x with rfl | rfl <;> rcases hcases y with rfl | rfl <;>
    norm_num [pairMass,hu,jcKernel,kimuraKernel,Prod.ext_iff,h10] <;> ring_nf
  all_goals
    split_ifs with h
    · ring
    · exact False.elim (h (by decide))

theorem jc_pair_upper (n : DNA → ℕ) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    likelihood n (pairMass (jcKernel θ)) ≤ jcPairUpper (n 0) (otherCount n 0) := by
  let p := (1+3*θ^2)/4
  have hp0 : (1/4:ℝ) ≤ p := by dsimp [p]; nlinarith [sq_nonneg θ]
  have hp1 : p ≤ 1 := by
    have hprod : 0 ≤ θ*(1-θ) := mul_nonneg hθ0 (by linarith)
    dsimp [p]
    nlinarith
  have hform : pairMass (jcKernel θ) = fun g => if g=0 then p else (1-p)/3 := by
    funext g
    rw [jc_pair_form]
    split_ifs <;> dsimp [p] <;> ring
  rw [hform,equal_other_factorization]
  have hb := binomial_floor_maximum (n 0) (otherCount n 0) (1/4) p
    (by norm_num) (by norm_num) hp0 hp1
  have hc : 0 ≤ (3:ℝ)^(otherCount n 0) := by positivity
  have hdiv := div_le_div_of_nonneg_right hb hc
  simpa [jcPairUpper,div_pow,mul_div_assoc] using hdiv

theorem clipped_jc_range (a b : ℕ) :
    (1/4:ℝ) ≤ clippedRate a b (1/4) ∧ clippedRate a b (1/4) ≤ 1 := by
  refine ⟨le_max_left _ _,?_⟩
  apply max_le (by norm_num)
  by_cases hn : a+b=0
  · have ha : a=0 := by omega
    have hb : b=0 := by omega
    simp [ha,hb]
  · have hN : 0 < (a:ℝ)+b := by exact_mod_cast Nat.pos_of_ne_zero hn
    exact (div_le_iff₀ hN).2 (by linarith [show (0:ℝ) ≤ b by positivity])

theorem jc_rate_realization (p : ℝ) (hp0 : (1/4:ℝ) ≤ p) (hp1 : p ≤ 1) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ (1+3*θ^2)/4=p := by
  let θ := Real.sqrt ((4*p-1)/3)
  have ha : 0 ≤ (4*p-1)/3 := by linarith
  have hθ : 0 ≤ θ := Real.sqrt_nonneg _
  have hs : θ^2=(4*p-1)/3 := Real.sq_sqrt ha
  exact ⟨θ,hθ,by nlinarith,by nlinarith⟩

/-- Exact two-leaf JC maximum in the closed fidelity interval, including empty
count categories. Strictly finite positive lengths can approach its endpoints. -/
theorem jc_pair_exact (n : DNA → ℕ) :
    IsGreatest {L : ℝ | ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧
      L = likelihood n (pairMass (jcKernel θ))}
      (jcPairUpper (n 0) (otherCount n 0)) := by
  let p := clippedRate (n 0) (otherCount n 0) (1/4)
  have hp := clipped_jc_range (n 0) (otherCount n 0)
  obtain ⟨θ,hθ0,hθ1,hθ⟩ := jc_rate_realization p hp.1 hp.2
  have hform : pairMass (jcKernel θ) = fun g => if g=0 then p else (1-p)/3 := by
    funext g
    rw [jc_pair_form]
    split_ifs
    · exact hθ
    · nlinarith
  constructor
  · refine ⟨θ,hθ0,hθ1,?_⟩
    rw [hform,equal_other_factorization]
    rfl
  · rintro L ⟨φ,hφ0,hφ1,rfl⟩
    exact jc_pair_upper n φ hφ0 hφ1

end
end CherryBounds
