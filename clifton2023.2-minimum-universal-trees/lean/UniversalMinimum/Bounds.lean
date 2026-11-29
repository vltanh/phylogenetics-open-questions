module

public import UniversalMinimum.Optimal

@[expose] public section

namespace UniversalMinimum

noncomputable def exponent : ℝ := 947 / 500

theorem exponent_positive : 0 < exponent := by norm_num [exponent]

def nearSeventyPercent (n : ℕ) : ℕ := (704*n+999)/1000

private theorem power_compare {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x^947 ≤ y^500) : x^exponent ≤ y := by
  rw [←pow_le_pow_iff_left₀ (Real.rpow_nonneg hx _) hy (by decide : (500:ℕ) ≠ 0)]
  rw [←Real.rpow_natCast (x^exponent) 500, ←Real.rpow_mul hx,
    show exponent * ((500:ℕ):ℝ) = ((947:ℕ):ℝ) by norm_num [exponent], Real.rpow_natCast]
  exact h

private theorem power_large : (704/1000:ℝ)^exponent ≤ 5145/10000 := by
  apply power_compare (by norm_num) (by norm_num)
  simp only [div_pow]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have h : (704:ℕ)^947 * 10000^500 ≤ 5145^500 * 1000^947 := by decide +kernel
  exact_mod_cast h

private theorem power_small : (1/2:ℝ)^exponent ≤ 2691/10000 := by
  apply power_compare (by norm_num) (by norm_num)
  simp only [div_pow]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have h : (1:ℕ)^947 * 10000^500 ≤ 2691^500 * 2^947 := by decide +kernel
  exact_mod_cast h

private theorem power_sides : (296/1000:ℝ)^exponent ≤ 997/10000 := by
  apply power_compare (by norm_num) (by norm_num)
  simp only [div_pow]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have h : (296:ℕ)^947 * 10000^500 ≤ 997^500 * 1000^947 := by decide +kernel
  exact_mod_cast h

private theorem slot_sum (n : ℕ) :
    ((slots n).map (fun k : ℕ => (k:ℝ)^exponent)).sum ≤ (10000/4618:ℝ)*(n:ℝ)^exponent := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases zero : n=0
    · subst n; simp [slots_zero,Real.zero_rpow (ne_of_gt exponent_positive)]
    have n0 : 0 < n := Nat.pos_of_ne_zero zero
    rw [slots_pos n0,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
    have limit : ((n/2:ℕ):ℝ) ≤ (1/2:ℝ)*n := by
      rw [show (1/2:ℝ)*n = (n:ℝ)/2 by ring,le_div_iff₀ (by norm_num)]
      exact_mod_cast (Nat.div_mul_le_self n 2)
    have power := Real.rpow_le_rpow (show 0 ≤ ((n/2:ℕ):ℝ) by positivity) limit exponent_positive.le
    rw [Real.mul_rpow (by norm_num : 0≤(1/2:ℝ)) (by positivity : 0≤(n:ℝ))] at power
    have nonneg := Real.rpow_nonneg (show 0≤(n:ℝ) by positivity) exponent
    have half := power.trans (mul_le_mul_of_nonneg_right power_small nonneg)
    have sub := ih (n/2) (by omega)
    nlinarith only [sub,half]

private theorem split704 {n : ℕ} (hn : 2 ≤ n) :
    split nearSeventyPercent n = (704*n+999)/1000 := by
  unfold split nearSeventyPercent
  omega

/-- The direct leaf-size threshold construction is at most n^(947/500).
Only three rational constant comparisons with integer exponents are used. -/
theorem host_power (n : ℕ) (hn : 0 < n) :
    (leaves (host nearSeventyPercent n):ℝ) ≤ (n:ℝ)^exponent := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases low : n=1
    · subst n; rw [host]; simp [leaves]
    have hn2 : 2 ≤ n := by omega
    let r := split nearSeventyPercent n
    have bounds : 2 ≤ r ∧ r≤n := split_bounds _ hn2
    have req : r = (704*n+999)/1000 := split704 hn2
    have partA : 1000*(r-1) ≤ 704*n := by omega
    have partB : 2*(n/2) ≤ n := by omega
    have partC : 1000*(n-r) ≤ 296*n := by omega
    have arith {d a k : ℕ} (pos : 0<d) (rel : d*k≤a*n) : (k:ℝ) ≤ (a:ℝ)/d * n := by
      have dpos : 0 < (d:ℝ) := by positivity
      rw [div_mul_eq_mul_div,le_div_iff₀ dpos, mul_comm (k:ℝ)]
      exact_mod_cast rel
    have powStep (k : ℕ) (x B : ℝ) (x0 : 0≤x) (rel : (k:ℝ) ≤ x*n) (estimate : x^exponent≤B) :
        (k:ℝ)^exponent ≤ B*(n:ℝ)^exponent := by
      have less := Real.rpow_le_rpow (show 0≤(k:ℝ) by positivity) rel exponent_positive.le
      rw [Real.mul_rpow x0 (by positivity : 0≤(n:ℝ))] at less
      exact less.trans (mul_le_mul_of_nonneg_right estimate (Real.rpow_nonneg (by positivity) _))
    have ah := powStep (r-1) (704/1000) (5145/10000) (by norm_num)
      (by simpa using arith (by decide : 0<1000) partA) power_large
    have bh := powStep (n/2) (1/2) (2691/10000) (by norm_num)
      (by simpa using arith (a:=1) (by decide : 0<2) (by simpa only [Nat.one_mul] using partB)) power_small
    have ch := powStep (n-r) (296/1000) (997/10000) (by norm_num)
      (by simpa using arith (by decide : 0<1000) partC) power_sides
    have small := ih (n/2) (by omega) (by omega)
    have large := ih (r-1) (by omega) (by omega)
    have sides := List.sum_le_sum (l:=slots (n-r)) (f:=fun k=> (leaves (host nearSeventyPercent k):ℝ))
      (g:=fun k => (k:ℝ)^exponent) (fun k hk =>
      ih k (lt_of_le_of_lt (each_slot_le hk) (by omega)) (each_slot_pos hk))
    have ss := slot_sum (n-r)
    have recurrence := host_recurrence nearSeventyPercent hn2
    rw [show split nearSeventyPercent n = r from rfl] at recurrence
    rw [recurrence, Nat.cast_add, Nat.cast_add]
    simp only [Nat.cast_list_sum,List.map_map,Function.comp_def]
    nlinarith only [small,large,ah,bh,ch,sides,ss,
      Real.rpow_nonneg (show 0≤(n:ℝ) by positivity) exponent]

theorem power_bound (n : ℕ) (hn : 0 < n) :
    ∃ H : Tree, Universal n H ∧ (leaves H:ℝ) ≤ (n:ℝ)^(947/500:ℝ) :=
  ⟨host nearSeventyPercent n,host_universal _ _,host_power n hn⟩

end UniversalMinimum
