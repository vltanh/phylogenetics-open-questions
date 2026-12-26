import YuleRecovery.Defs

namespace YuleRecovery

private theorem den_pos (x z : ℝ) (hx : 0 ≤ x) (hz1 : z ≤ 1) :
    0 < 1 + x * (1-z) := by
  have h := mul_nonneg hx (sub_nonneg.mpr hz1)
  linarith

private theorem geom_mem (x z : ℝ) (hx : 0 ≤ x)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) : 0 ≤ geom x z ∧ geom x z ≤ 1 := by
  have hd := den_pos x z hx hz1
  unfold geom
  constructor
  · exact div_nonneg hz hd.le
  · apply (div_le_iff₀ hd).2
    have h := mul_nonneg hx (sub_nonneg.mpr hz1)
    nlinarith

private theorem geom_comp (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    geom x (geom y z) = geom (x+y+x*y) z := by
  have hxy : 0 ≤ x+y+x*y := by nlinarith [mul_nonneg hx hy]
  have h1 : 1+y*(1-z) ≠ 0 := ne_of_gt (den_pos y z hy hz1)
  have h2 : 1+x*(1-z/(1+y*(1-z))) ≠ 0 := by
    simpa [geom] using
      (ne_of_gt (den_pos x (geom y z) hx (geom_mem y z hy hz hz1).2))
  have h3 : 1+(x+y+x*y)*(1-z) ≠ 0 := ne_of_gt (den_pos _ _ hxy hz1)
  unfold geom
  apply (div_eq_div_iff h2 h3).2
  field_simp [h1] <;> ring

private theorem thin (x p z : ℝ) (hx : 0 ≤ x) (hp : 0 ≤ p)
    (hp1 : p ≤ 1) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    geom x (1-p+p*z) - geom x (1-p) = survival p x * geom (p*x) z := by
  have hq1 : 1-p+p*z ≤ 1 := by
    nlinarith [mul_nonneg hp (sub_nonneg.mpr hz1)]
  have hq2 : 1-p ≤ 1 := by linarith
  have h1 : 1+x*(1-(1-p+p*z)) ≠ 0 := ne_of_gt (den_pos _ _ hx hq1)
  have h2 : 1+x*(1-(1-p)) ≠ 0 := ne_of_gt (den_pos _ _ hx hq2)
  have h3 : 1+p*x ≠ 0 := by nlinarith [mul_nonneg hp hx]
  have h4 : 1+(p*x)*(1-z) ≠ 0 := ne_of_gt (den_pos _ _ (mul_nonneg hp hx) hz1)
  unfold geom survival
  field_simp [h1, h2, h3, h4] <;> ring

theorem recovery_kernel (x p y z : ℝ) (hx : 0 ≤ x) (hp : 0 ≤ p)
    (hp1 : p ≤ 1) (hy : 0 ≤ y) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    geom x (1-p+p*geom y z) - geom x (1-p) =
      survival p x * geom (recoveryOdds p x y) z := by
  have hw := geom_mem y z hy hz hz1
  calc
    geom x (1-p+p*geom y z) - geom x (1-p) =
        survival p x * geom (p*x) (geom y z) :=
      thin x p (geom y z) hx hp hp1 hw.1 hw.2
    _ = survival p x * geom (recoveryOdds p x y) z := by
      rw [geom_comp (p*x) y z (mul_nonneg hp hx) hy hz hz1, recoveryOdds]

theorem survival_mass (x p : ℝ) (hx : 0 ≤ x) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    1 - geom x (1-p) = survival p x := by
  have h := thin x p 1 hx hp hp1 (by norm_num) (by norm_num)
  simpa [geom] using h

theorem recovery_formula (M : (Odds → ℝ) → ℝ) (p y z c new : ℝ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hy : 0 ≤ y) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    c * (M (fun x => geom x.1 (1-p+p*geom y z) - geom x.1 (1-p)) /
         M (fun x => 1 - geom x.1 (1-p))) + new =
    c * (M (fun x => survival p x.1 * geom (recoveryOdds p x.1 y) z) /
         M (fun x => survival p x.1)) + new := by
  have hn :
      (fun x : Odds => geom x.1 (1-p+p*geom y z) - geom x.1 (1-p)) =
      (fun x : Odds => survival p x.1 * geom (recoveryOdds p x.1 y) z) := by
    funext x
    exact recovery_kernel x.1 p y z x.2 hp hp1 hy hz hz1
  have hd : (fun x : Odds => 1 - geom x.1 (1-p)) =
      (fun x : Odds => survival p x.1) := by
    funext x
    exact survival_mass x.1 p x.2 hp hp1
  rw [hn, hd]

theorem forgetting_bound (a b c d : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hb : 0 ≤ b) (hb1 : b ≤ 1) (hc : 0 ≤ c) :
    |(c*a+d)-(c*b+d)| ≤ c := by
  apply abs_le.mpr
  constructor
  · nlinarith [mul_nonneg hc (sub_nonneg.mpr hb1), mul_nonneg hc ha]
  · nlinarith [mul_nonneg hc (sub_nonneg.mpr ha1), mul_nonneg hc hb]

end YuleRecovery
