module

public import CalibratedGap.Defs

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset

namespace CalibratedGap

private lemma exponentialTerm (t r d c : ℝ) (hr : d < r) :
    (∫ u in 0..t, Real.exp (-r * u) * (c * Real.exp (-d * (t-u)))) =
      (c / (r - d)) * (Real.exp (-d * t) - Real.exp (-r * t)) := by
  let F := fun u : ℝ => -(c / (r - d)) * Real.exp (-r * u + -d * (t-u))
  have hf : ∀ u : ℝ, HasDerivAt F
      (Real.exp (-r * u) * (c * Real.exp (-d * (t-u)))) u := by
    intro u
    have h := ((((hasDerivAt_id' u).const_mul (-r)).add
      (((hasDerivAt_id' u).const_sub t).const_mul (-d))).exp).const_mul (-(c / (r-d)))
    convert h using 1
    rw [Pi.add_apply, Real.exp_add]
    have ne := (sub_pos.mpr hr).ne'
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F)
    (fun x _ => hf x) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [F]
  ring

lemma rateStrict {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    kingmanRate a < kingmanRate b := by
  unfold kingmanRate
  rw [← Nat.choose_two_right, ← Nat.choose_two_right]
  apply lt_of_lt_of_le _ (Nat.choose_le_choose 2 hab)
  rw [Nat.choose_succ_succ a 1,Nat.choose_one_right]
  exact Nat.lt_add_of_pos_left ha

lemma rateSum {ell r : ℕ} (h : 1 ≤ ell) :
    (∑ j ∈ Icc ell (ell+r+1), 1 /
      ∏ k ∈ (Icc ell (ell+r+1)).erase j, ((kingmanRate k : ℝ) - kingmanRate j)) = 0 := by
  let s := Icc ell (ell+r+1)
  have hc : 1 < s.card := by simp only [s,Nat.card_Icc]; omega
  have hi : Set.InjOn (fun j => -(kingmanRate j : ℝ)) (s : Set ℕ) := by
    intro i hi j hj e
    have hu := h.trans (mem_Icc.mp hi).1
    have hv := h.trans (mem_Icc.mp hj).1
    have he : kingmanRate i = kingmanRate j := by simpa using e
    rcases lt_trichotomy i j with hlt|heq|hgt
    · exact False.elim ((rateStrict hu hlt).ne he)
    · exact heq
    · exact False.elim ((rateStrict hv hgt).ne he.symm)
  have hd : (1 : Polynomial ℝ).degree < s.card := by
    rw [Polynomial.degree_one]
    exact_mod_cast lt_trans Nat.zero_lt_one hc
  have hn : s.card - 1 ≠ 0 := by omega
  have hco := Lagrange.coeff_eq_sum hi hd
  simp only [Polynomial.coeff_one,ite_eq_right hn,Polynomial.eval_one,neg_sub_neg] at hco
  exact hco.symm

lemma rateExp (j : ℕ) (t : ℝ) :
    (Real.exp (-t)) ^ kingmanRate j = Real.exp (-(kingmanRate j : ℝ) * t) := by
  rw [← Real.exp_natCast_mul, mul_neg,neg_mul]

/-- `thm:kingman` The mass of an ordered path of specified pair mergers is a rational polynomial in branch survival. -/
theorem prescribed_kingman_path (ell r : ℕ) (h : 1 ≤ ell) (t : ℝ) (ht : 0 ≤ t) :
    mergerMass ell r t = ∑ j ∈ Finset.Icc ell (ell + r),
      (Real.exp (-t)) ^ kingmanRate j /
        ∏ h ∈ (Finset.Icc ell (ell + r)).erase j,
          ((kingmanRate h : ℝ) - kingmanRate j) := by
  induction r generalizing t with
  | zero => simp [mergerMass,rateExp]
  | succ r ih =>
    let s := Icc ell (ell+r)
    let z := ell+r+1
    let R := (kingmanRate z : ℝ)
    let a := fun j => 1 / ∏ k ∈ s.erase j, ((kingmanRate k : ℝ) - kingmanRate j)
    let b := fun j => 1 / ∏ k ∈ (insert z s).erase j, ((kingmanRate k : ℝ) - kingmanRate j)
    let e := fun j t => Real.exp (-(kingmanRate j : ℝ)*t)
    have hl (j) (hj : j ∈ s) : (kingmanRate j : ℝ) < R := by
      obtain ⟨hu,hv⟩ := mem_Icc.mp hj
      unfold R z
      exact_mod_cast rateStrict (h.trans hu) (Nat.lt_succ_of_le hv)
    have hn : z ∉ s := by simp [s,z]
    have hz : Icc ell (ell+r+1) = insert z s := by
      ext j
      simp only [s,z,mem_insert,mem_Icc]
      omega
    have hs : b z + ∑ j ∈ s, b j = 0 := by
      have he := rateSum (r := r) h
      rw [hz,sum_insert hn] at he
      exact he
    have hb (j) (hj : j ∈ s) : a j / (R - kingmanRate j) = b j := by
      have hne : z ≠ j := by intro he; exact hn (he.symm ▸ hj)
      unfold b a R
      rw [erase_insert_of_ne hne,prod_insert (notMem_mono (erase_subset _ _) hn)]
      simp [div_eq_mul_inv,mul_comm]
    rw [mergerMass]
    calc
      _ = ∫ u in 0..t, ∑ j ∈ s, Real.exp (-R*u) * (a j * e j (t-u)) := by
          apply intervalIntegral.integral_congr
          intro u hu
          rw [Set.uIcc_of_le ht] at hu
          simp only [ih _ (sub_nonneg.mpr hu.2),rateExp]
          rw [← mul_sum]
          congr 1
          exact sum_congr rfl fun j _ => by simp [a,e,s,div_eq_mul_inv,mul_comm]
      _ = ∑ j ∈ s, b j * (e j t - e z t) := by
          rw [intervalIntegral.integral_finsetSum]
          · apply sum_congr rfl
            intro j hj
            exact (exponentialTerm t R _ (a j) (hl j hj)).trans (by rw [hb j hj])
          · intro j _
            unfold e
            exact Continuous.intervalIntegrable (by fun_prop) _ _
      _ = b z * e z t + ∑ j ∈ s, b j * e j t := by
          simp only [mul_sub,sum_sub_distrib, ← sum_mul]
          linear_combination -e z t * hs
      _ = _ := by
          rw [← sum_insert hn (f := fun j => b j * e j t)]
          change _ = ∑ j ∈ Icc ell (ell+r+1), _ / ∏ k ∈ (Icc ell (ell+r+1)).erase j, _
          rw [hz]
          exact sum_congr rfl fun j _ => by simp [b,e,rateExp,div_eq_mul_inv,mul_comm]

end CalibratedGap
