import EvenFive.Spacing

/-! The internal contribution is bounded by doubling. For large patterns this error decays exponentially. -/
namespace EvenFive

private def discount (k : ℕ) : ℚ := if k=6 then 3 else 0

private theorem load_error {K k x y : ℕ} (S : Through K) (old : Spacing K x)
    (hk : 6 ≤ k) (hu : k ≤ K) (hn : k ≤ x+y) (hy : y ≤ x) (hx : x ≤ y+1) :
    let w := load k (x+y) - scale x y * center k x y
    (x < k → w=0) ∧ -(2*((k+1)/2 : ℕ):ℚ) / 2^k ≤ w ∧
    w ≤ 4*((k:ℚ)-discount k)/2^k := by
  dsimp only
  have ⟨hl,hh⟩ := center_bounds S old hk hu hn hy
  have cp := (load_bound S (show 1 ≤ k/2 by omega) (by omega) x).1.trans hl
  have cq := hh.trans (load_bound S (show 1 ≤ (k+1)/2 by omega) (by omega) x).2
  have cd : discount k ≤ center k x y := by
    unfold discount
    split
    · next e =>
        subst k; rw [center_even 3, load_three (by omega)]
    exact cp
  have kk : ((k:ℚ)-discount k) ≥ 0 := by
    have uu : (((k+1)/2:ℕ):ℚ) ≤ k := by exact_mod_cast (show (k+1)/2≤k by omega)
    linarith
  by_cases ub : x<k
  · have e : load k (x+y) - scale x y * center k x y=0 := by
      rw [load_rec S (by omega) hu hn hy hx]
      simp [mass,share,f_small ub, f_small (show y<k by omega)]
    rw [e]
    refine ⟨fun _ => rfl,div_nonpos_of_nonpos_of_nonneg ?_ (by positivity),by positivity⟩
    exact neg_nonpos.mpr (by positivity)
  have lk := hh.trans (old.mono (by omega) (by omega) hu (by omega))
  have lk' := (load_bound S (by omega) hu x).2
  have ⟨hs,hw⟩ := scale_range (by omega) hy
  have ⟨ha,hm,_,ht,_⟩ := mass_bounds S (by omega) hu hn hy hx
  have r := response_lower S (by omega) hu hn hy hx _ _ le_rfl lk cp (by linarith)
  refine ⟨fun z => (ub z).elim,?_,?_⟩
  · have fg := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hw cp).trans (mul_le_mul_of_nonneg_left cq (by norm_num)))
      (show (0:ℚ) ≤ 1/2^k by positivity)
    field_simp at r fg ⊢
    linarith only [r,fg]
  · have s : share k x y * load k x - mass k x y * center k x y ≤
        2/2^k*((k:ℚ)-discount k) := by
      linarith only [mul_le_mul_of_nonneg_left lk' ha, mul_le_mul_of_nonneg_right hm cp,
        mul_le_mul_of_nonneg_left cd ha, mul_le_mul_of_nonneg_right (hm.trans ht) kk]
    have t := (mul_le_mul_of_nonneg_left s hs).trans
      (mul_le_mul_of_nonneg_right hw (by positivity))
    rw [load_rec S (by omega) hu hn hy hx]
    field_simp at t ⊢
    linarith only [t]

private theorem exponential_bound {k : ℕ} (hk : 10 ≤ k) :
    (25:ℚ) * (k:ℚ)^2 ≤ 3 * 2^k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k h ih =>
    push_cast
    rw [pow_succ (2:ℚ) k]
    have he : (10:ℚ) ≤ k := by exact_mod_cast h
    nlinarith [sq_nonneg ((k:ℚ)-10)]

private theorem rate_floor {k x : ℕ} (hk : 6 ≤ k) :
    2 / (k:ℚ) ≤ rate (k/2) x := by
  have h : (6:ℚ) ≤ k := by exact_mod_cast hk
  have hh : (0:ℚ) < ((k/2:ℕ):ℚ) := by exact_mod_cast (show 0<k/2 by omega)
  unfold rate
  split
  · rw [div_le_iff₀ (by linarith)]
    linarith
  rw [div_le_div_iff₀ (by linarith) hh,one_mul]
  exact_mod_cast (show 2*(k/2)≤k by omega)

private theorem margin {k x : ℕ} (hk : 6 ≤ k) (hx : k ≤ x) :
    1/(k:ℚ) + 4*((k:ℚ)-discount k)/2^k + ((2*((k+1+1)/2):ℕ):ℚ) / 2^(k+1)
      ≤ factor k x * rate (k/2) x := by
  by_cases he : k ≤ 9
  · have hl : 6 ≤ x := by omega
    interval_cases k <;> norm_num [discount,factor,rate,not_lt.mpr hx,hl]
  have h := exponential_bound (k:=k) (by omega)
  have hp : (0:ℚ)<k := by positivity
  have u : (((k+1+1)/2:ℕ):ℚ) ≤ k := by exact_mod_cast (show (k+1+1)/2≤k by omega)
  rw [factor,ite_eq_right (not_lt.mpr hx),ite_eq_right (show k≠6 by omega),
    discount,ite_eq_right (show k≠6 by omega)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (rate_floor hk) (by norm_num))
  rw [pow_succ]
  push_cast
  field_simp
  linarith only [h,mul_le_mul_of_nonneg_left u hp.le]

theorem spacing_of_through {K : ℕ} (S : Through K) (m : ℕ) : Spacing K m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro k hk hu hn
    by_cases small : k ≤ 5
    · exact small_spacing S hk small hu hn
    let x := (m+1)/2
    let y := m/2
    have e : m=x+y := by unfold x y; omega
    have hy : y ≤ x := by unfold x y; omega
    have hx : x ≤ y+1 := by unfold x y; omega
    have old := ih x (by omega)
    have hc := central_gap S old (by omega) hu (by omega) hy hx
    have r := load_error S old (show 6 ≤ k by omega) (by omega) (by omega) hy hx
    have s := load_error S old (by omega) hu (by omega) hy hx
    dsimp only at r s
    rw [e,rate,ite_eq_right (by omega : ¬((k=3 ∧ 6 ≤ x+y) ∨ k=4))]
    by_cases hsmall : x<k
    · rw [factor,ite_eq_left hsmall] at hc
      have hd : (0:ℚ)<1/k := by positivity
      have hh := rate_floor (x:=x) (k:=k) (by omega)
      rw [show (2:ℚ)/k=2*(1/k) by ring] at hh
      linarith only [hc,hh,r.1 hsmall,s.1 (by omega),hd]
    have h := margin (k:=k) (x:=x) (by omega) (by omega)
    have low := s.2.1
    rw [neg_div] at low
    push_cast at h
    linarith only [hc,r.2.2,low,h]

end EvenFive
