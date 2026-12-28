import Padding.Finite

noncomputable section

namespace Padding

private theorem five_product_le (a b c d e : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) :
    a*b*c*d*e ≤ ((a+b+c+d+e)/5)^5 := by
  let v : Fin 5 → ℝ := ![a,b,c,d,e]
  have hv : ∀ i ∈ (Finset.univ : Finset (Fin 5)), 0 ≤ v i := by
    intro i _
    fin_cases i <;> simp [v] <;> assumption
  have h := Real.geom_mean_le_arith_mean Finset.univ
    (fun _ : Fin 5 => (1 : ℝ)) v (by intro i _; norm_num) (by norm_num) hv
  have hp : 0 ≤ a*b*c*d*e := by positivity
  have h' : (a*b*c*d*e) ^ (((5 : ℕ) : ℝ)⁻¹) ≤ (a+b+c+d+e)/5 := by
    simpa [v, Fin.sum_univ_succ, Fin.prod_univ_succ, Real.rpow_one, mul_assoc, add_assoc] using h
  have h5 := pow_le_pow_left₀ (Real.rpow_nonneg hp _) h' 5
  rw [Real.rpow_inv_natCast_pow hp (show (5 : ℕ) ≠ 0 by decide)] at h5
  exact h5

/-- The exact sharp degree-five bound for one block on the MP topology. -/
theorem homogeneous_bound (a b c d e : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) :
    a*b*e*(a*c+b*d) ≤ (4/3125 : ℝ)*(a+b+c+d+e)^5 := by
  rcases le_total a b with hab | hba
  · have hcross : a*c+b*d ≤ b*(c+d) := by nlinarith [mul_nonneg hc (sub_nonneg.mpr hab)]
    have hmul := mul_le_mul_of_nonneg_left hcross (show 0 ≤ a*b*e by positivity)
    have hgm := five_product_le a (b/2) (b/2) (c+d) e
      ha (by positivity) (by positivity) (by positivity) he
    norm_num at hgm
    nlinarith [hgm]
  · have hcross : a*c+b*d ≤ a*(c+d) := by nlinarith [mul_nonneg hd (sub_nonneg.mpr hba)]
    have hmul := mul_le_mul_of_nonneg_left hcross (show 0 ≤ a*b*e by positivity)
    have hgm := five_product_le (a/2) (a/2) b (c+d) e
      (by positivity) (by positivity) hb (by positivity) he
    norm_num at hgm
    nlinarith [hgm]

theorem homogeneous_sharp (q : ℝ) :
    (2*q/5)*(q/5)*(q/5)*((2*q/5)*(q/5)+(q/5)*0) =
      (4/3125 : ℝ)*q^5 := by ring

private def inflated (p : Params) (i : Fin 5) : ℝ := p i + total p ^ 2

theorem incompatible_inflated (p : Params) (hp : valid p) :
    site .t1 .g p ≤ inflated p 0 * inflated p 2 + inflated p 1 * inflated p 3 := by
  have hq := total_nonneg p hp
  have h0 := (hp 0).1
  have h1 := (hp 1).1
  have h2 := (hp 2).1
  have h3 := (hp 3).1
  have h4 := (hp 4).1
  have h2q := edge_le_total p hp 2
  have h3q := edge_le_total p hp 3
  have h4q := edge_le_total p hp 4
  have hpair : p 0*p 3+p 1*p 2 ≤ total p*(p 0+p 1) := by
    nlinarith [mul_nonneg h0 (sub_nonneg.mpr h3q),
      mul_nonneg h1 (sub_nonneg.mpr h2q)]
  have hmul : p 4*(p 0*p 3+p 1*p 2) ≤ total p^2*(p 0+p 1) := by
    calc
      _ ≤ p 4*(total p*(p 0+p 1)) := mul_le_mul_of_nonneg_left hpair h4
      _ ≤ total p*(total p*(p 0+p 1)) := by gcongr
      _ = _ := by ring
  have hrest : 0 ≤ total p ^ 2 * (p 2+p 3) := by positivity
  have hfour : 0 ≤ total p ^ 4 := by positivity
  have h := incompatible_bound p hp
  unfold inflated
  nlinarith

theorem block_bound (p : Params) (hp : valid p) :
    site .t1 .f p * site .t1 .g p * site .t1 .s1 p * site .t1 .s2 p ≤
      (4/3125 : ℝ)*(total p+5*total p^2)^5 := by
  have hu : ∀ i, 0 ≤ inflated p i := by intro i; exact add_nonneg (hp i).1 (sq_nonneg _)
  have hu0 := hu 0
  have hu1 := hu 1
  have hu2 := hu 2
  have hu3 := hu 3
  have hu4 := hu 4
  have hucross : 0 ≤ inflated p 0 * inflated p 2 + inflated p 1 * inflated p 3 := by positivity
  have hf := single_site_bound .f (Or.inl rfl) p hp
  have hs1 := single_site_bound .s1 (Or.inr (Or.inl rfl)) p hp
  have hs2 := single_site_bound .s2 (Or.inr (Or.inr rfl)) p hp
  change site .t1 .f p ≤ inflated p 4 at hf
  change site .t1 .s1 p ≤ inflated p 0 at hs1
  change site .t1 .s2 p ≤ inflated p 1 at hs2
  have hg := incompatible_inflated p hp
  have hfn := (site_bounds .t1 .f p hp).1
  have hgn := (site_bounds .t1 .g p hp).1
  have hs1n := (site_bounds .t1 .s1 p hp).1
  have hs2n := (site_bounds .t1 .s2 p hp).1
  have hprod : site .t1 .f p * site .t1 .g p * site .t1 .s1 p * site .t1 .s2 p ≤
      inflated p 4 * (inflated p 0 * inflated p 2 + inflated p 1 * inflated p 3) *
        inflated p 0 * inflated p 1 := by gcongr
  have hgm := homogeneous_bound (inflated p 0) (inflated p 1) (inflated p 2)
    (inflated p 3) (inflated p 4) (hu 0) (hu 1) (hu 2) (hu 3) (hu 4)
  have hsum : inflated p 0 + inflated p 1 + inflated p 2 + inflated p 3 + inflated p 4 =
      total p + 5*total p^2 := by simp [inflated, total, Fin.sum_univ_succ]; ring
  rw [hsum] at hgm
  nlinarith

theorem pow_exp_bound (q t : ℝ) (k : ℕ) (hq : 0 ≤ q) (ht : 0 < t) (hk : 0 < k) :
    q^k * Real.exp (-t*q) ≤ ((k : ℝ)/t)^k * Real.exp (-(k : ℝ)) := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hbase := Real.mul_exp_neg_le_exp_neg_one (t*q/(k : ℝ))
  have hmul := mul_le_mul_of_nonneg_left hbase (div_nonneg hkR.le ht.le)
  have heq : (k : ℝ)/t * (t*q/(k : ℝ)) = q := by
    field_simp [ht.ne', hkR.ne'] <;> ring
  have hstep : q*Real.exp (-t*q/(k : ℝ)) ≤ ((k : ℝ)/t)*Real.exp (-1) := by
    rw [← mul_assoc, heq] at hmul
    simpa only [neg_mul, neg_div] using hmul
  have hpow := pow_le_pow_left₀ (mul_nonneg hq (Real.exp_nonneg _)) hstep k
  have hex : (k : ℝ)*(-t*q/(k : ℝ)) = -t*q := by
    field_simp [hkR.ne'] <;> ring
  simpa only [mul_pow, ← Real.exp_natCast_mul, hex, mul_neg, mul_one] using hpow

theorem likelihood_factor (m N : ℕ) (p : Params) :
    likelihood .t1 m N p =
      (site .t1 .f p * site .t1 .g p * site .t1 .s1 p * site .t1 .s2 p)^m *
        site .t1 .f p * site .t1 .zero p^N := by
  unfold likelihood
  simp only [mul_pow, pow_succ]
  ring

theorem likelihood_small (m N : ℕ) (hN : 0 < N) (p : Params) (hp : valid p)
    (hsmall : total p ≤ 1/1000) : likelihood .t1 m N p ≤ smallUpper m N := by
  let q := total p
  let k := 5*m+1
  let a : ℝ := 999/1000
  let c : ℝ := 201/200
  have hq : 0 ≤ q := total_nonneg p hp
  have hNs : 0 < (N : ℝ) := by exact_mod_cast hN
  have hk : 0 < k := by dsimp [k]; omega
  have hqs : q ≤ 1/1000 := hsmall
  have hu : q+5*q^2 ≤ c*q := by
    have h := mul_nonneg hq (show 0 ≤ 1/1000-q by linarith)
    dsimp [c]
    nlinarith
  have hf := single_site_bound .f (Or.inl rfl) p hp
  have h4 := edge_le_total p hp 4
  have hfn := (site_bounds .t1 .f p hp).1
  have hgn := (site_bounds .t1 .g p hp).1
  have hs1n := (site_bounds .t1 .s1 p hp).1
  have hs2n := (site_bounds .t1 .s2 p hp).1
  have h0n := (site_bounds .t1 .zero p hp).1
  have hf' : site .t1 .f p ≤ c*q := by
    change site .t1 .f p ≤ p 4+total p^2 at hf
    change p 4 ≤ q at h4
    change site .t1 .f p ≤ p 4+q^2 at hf
    nlinarith [sq_nonneg q]
  have hb := block_bound p hp
  change _ ≤ (4/3125 : ℝ)*(q+5*q^2)^5 at hb
  have hb' : site .t1 .f p * site .t1 .g p * site .t1 .s1 p * site .t1 .s2 p ≤
      (4/3125 : ℝ)*(c*q)^5 := by
    refine hb.trans ?_
    gcongr
  have h0 := constant_small_bound p hp
  have h0' : site .t1 .zero p ≤ Real.exp (-a*q) := by
    have hqa := mul_nonneg hq (show 0 ≤ 1/1000-q by linarith)
    have hex := Real.add_one_le_exp (-a*q)
    change site .t1 .zero p ≤ 1-q+q^2 at h0
    dsimp [a] at *
    nlinarith
  have hpow : likelihood .t1 m N p ≤
      ((4/3125 : ℝ)*(c*q)^5)^m * (c*q) * (Real.exp (-a*q))^N := by
    rw [likelihood_factor]
    gcongr
  have hrewrite : ((4/3125 : ℝ)*(c*q)^5)^m * (c*q) * (Real.exp (-a*q))^N =
      (4/3125 : ℝ)^m * c^k * (q^k * Real.exp (-(a*N)*q)) := by
    have he : (N : ℝ)*(-a*q) = -(a*N)*q := by ring
    have hkexpand : k = m+m+m+m+m+1 := by dsimp [k]; omega
    rw [← Real.exp_natCast_mul, he, hkexpand]
    simp only [mul_pow, pow_add, pow_succ, pow_zero, one_mul, mul_one]
    ring
  rw [hrewrite] at hpow
  have hmax := pow_exp_bound q (a*N) k hq (by dsimp [a]; positivity) hk
  have hmax' := mul_le_mul_of_nonneg_left hmax
    (show 0 ≤ (4/3125 : ℝ)^m*c^k by dsimp [c]; positivity)
  have heq : (4/3125 : ℝ)^m*c^k * (((k : ℝ)/(a*N))^k*Real.exp (-(k : ℝ))) =
      smallUpper m N := by
    unfold smallUpper
    dsimp [k, a, c]
    ring
  rw [heq] at hmax'
  exact hpow.trans hmax'

theorem likelihood_large (m N : ℕ) (p : Params) (hp : valid p)
    (hlarge : 1/1000 ≤ total p) : likelihood .t1 m N p ≤ largeUpper m N := by
  obtain ⟨hf0, hf1⟩ := site_bounds .t1 .f p hp
  obtain ⟨hg0, hg1⟩ := site_bounds .t1 .g p hp
  obtain ⟨hs10, hs11⟩ := site_bounds .t1 .s1 p hp
  obtain ⟨hs20, hs21⟩ := site_bounds .t1 .s2 p hp
  have h0 := site_bounds .t1 .zero p hp
  have hconst := constant_global_bound p hp
  have hconst' : site .t1 .zero p ≤ (4999/5000 : ℝ) := by linarith
  have hnonconstant : site .t1 .f p^(m+1) * site .t1 .g p^m *
      site .t1 .s1 p^m * site .t1 .s2 p^m ≤ 1 := by
    calc
      _ ≤ (1:ℝ)^(m+1)*1^m*1^m*1^m := by gcongr <;> positivity
      _ = 1 := by norm_num
  have h := mul_le_mul_of_nonneg_right hnonconstant (pow_nonneg h0.1 N)
  have hpow := pow_le_pow_left₀ h0.1 hconst' N
  unfold likelihood largeUpper
  simpa only [one_mul] using h.trans (by simpa only [one_mul] using hpow)

theorem likelihood_upper (m N : ℕ) (hN : 0 < N) (p : Params) (hp : valid p) :
    likelihood .t1 m N p ≤ max (largeUpper m N) (smallUpper m N) := by
  by_cases h : total p ≤ 1/1000
  · exact (likelihood_small m N hN p hp h).trans (le_max_right _ _)
  · exact (likelihood_large m N p hp (le_of_lt (lt_of_not_ge h))).trans (le_max_left _ _)

end Padding
