module

public import InversionMoments.SparseRisk

open scoped Classical

public section

namespace InversionMoments

open Finset Filter Topology

private theorem ratio_bound (n L : ℕ) (hn : 0 < (n:ℝ)) (s q C : ℝ) (hs : 0 < s) (hq : 0 < q) :
    let mu := q*(n*s)
    (Real.sqrt mu + mu*C/Real.log n + (2*mu^2+mu)*(2 * L/n)) / (n*s) =
      q/Real.sqrt mu + q*C/Real.log n + (2*q^2*s+q/n)*(2*L) := by
  intro mu
  have hm : 0 < mu := by unfold mu; positivity
  have e : Real.sqrt mu / (n*s) = q / Real.sqrt mu := by
    rw [div_eq_div_iff (by positivity) (by positivity),← sq,Real.sq_sqrt hm.le]
  rw [add_div,add_div,e]
  unfold mu
  ring_nf
  field_simp
  ring

theorem sparse_limit (L : ℕ) (hp : 0 < L)
    (pi : Fin L → ℝ) (p : ∀ i, 0 < pi i) (hpi : exposure pi = 1)
    (C : ℝ) (hc : 0 ≤ C) (c : ∀ i, -Real.log (pi i) ≤ C)
    (q : ℝ) (hq : 0 < q) (s : ℕ → ℝ) (hs : Tendsto s atTop (𝓝 0))
    (hdense : Tendsto (fun n : ℕ => (n:ℝ)*s n) atTop atTop)
    (w d : (n m : ℕ) → (Fin m → Fin n) → (Fin m → Fin L) → ℝ)
    (wn : ∀ n m x y, 0 ≤ w n m x y) (ws : ∀ n m x, ∑ y, w n m x y = 1)
    (hd : ∀ᶠ n in atTop, ∀ m x y, ∃ X, isOrder X ∧
      orbitBest pi X (applyHistory X (marks x y)) (d n m x y)) :
    Tendsto (fun n : ℕ =>
      let mu := q*(n*s n)
      (∑' m, poissonMass mu m * errorByCount n L m mu (w n m) (d n m)) /
        (n*s n)) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have root : Tendsto (fun n : ℕ => Real.sqrt (q*(n*s n))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (hdense.const_mul_atTop hq)
  have lim : Tendsto (fun n : ℕ => q/Real.sqrt (q*(n*s n)) + q*C/Real.log n +
      (2*q^2*s n+q/n)*(2*L)) atTop (𝓝 0) := by
    have a := root.const_div_atTop q
    have b := (Real.tendsto_log_atTop.comp hn).const_div_atTop (q*C)
    have l := ((hs.const_mul (2*q^2)).add (hn.const_div_atTop q)).mul_const ((2:ℝ)*L)
    simpa only [Function.comp_apply,mul_zero,zero_mul,add_zero] using ((a.add b).add l)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
  · filter_upwards [hdense.eventually (eventually_gt_atTop 0)] with n u
    apply div_nonneg _ u.le
    apply tsum_nonneg
    intro m
    exact mul_nonneg ((poisson_normalized _ (mul_pos hq u).le).1 m)
      (div_nonneg (sum_nonneg fun x _ => sum_nonneg fun y _ =>
        mul_nonneg (wn n m x y) (abs_nonneg _)) (by positivity))
  filter_upwards [hd,hdense.eventually (eventually_gt_atTop 0),
    eventually_ge_atTop 2,eventually_ge_atTop L] with n j u nn hl
  have k : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have v := sparse_risk n L nn hp hl pi p hpi C hc c _ (mul_pos hq u)
    (w n) (d n) (wn n) (ws n) j
  exact (div_le_div_of_nonneg_right v.2 u.le).trans_eq
    (ratio_bound n L k _ _ _ (pos_of_mul_pos_right u k.le) hq)

end InversionMoments
