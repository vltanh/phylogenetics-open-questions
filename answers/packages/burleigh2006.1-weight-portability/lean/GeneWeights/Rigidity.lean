import GeneWeights.Observation

open scoped Topology
namespace GeneWeights

/-- One derivative suffices; no approximation near the unresolved branch is used. -/
theorem logWeight_hasDerivAt (r u : ℝ) (hr : 0 ≤ r ∧ r ≤ 1)
    (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt (logWeight r)
      (3*r / ((1+2*u*r)*(1-u*r))) u := by
  have hhigh : HasDerivAt (fun x : ℝ => 1+2*x*r) (2*r) u := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      ((hasDerivAt_id u).mul_const (2*r)).const_add 1
  have hlow : HasDerivAt (fun x : ℝ => 1-x*r) (-r) u := by
    simpa using ((hasDerivAt_id u).mul_const r).const_sub 1
  have hd := (hhigh.log (ne_of_gt (high_pos r u hr hu0))).sub
    (hlow.log (ne_of_gt (base_pos r u hr hu0 hu1)))
  apply hd.congr_deriv
  change 2*r/(1+2*u*r) - (-r)/(1-u*r) = 3*r/((1+2*u*r)*(1-u*r))
  rw [div_sub_div _ _ (ne_of_gt (high_pos r u hr hu0)) (ne_of_gt (base_pos r u hr hu0 hu1))]
  congr 1
  ring

/-- If two model weights stay proportional at all ILS levels, the reliabilities
are equal. Evaluating the derivative identity at three points proves rigidity. -/
theorem proportional_rigidity (a b k : ℝ)
    (ha0 : 0 < a) (ha1 : a ≤ 1) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (h : ∀ u : ℝ, 0 < u → u < 1 → logWeight a u = k*logWeight b u) :
    a=b ∧ k=1 := by
  have poly (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) :
      (a-k*b) + (a*b-k*a*b)*u + (2*k*a^2*b-2*a*b^2)*u^2 = 0 := by
    have he : logWeight a =ᶠ[𝓝 u] (fun x => k*logWeight b x) := by
      filter_upwards [Ioo_mem_nhds hu0 hu1] with x hx
      exact h x hx.1 hx.2
    have da := logWeight_hasDerivAt a u ⟨ha0.le,ha1⟩ hu0 hu1
    have db := (logWeight_hasDerivAt b u ⟨hb0.le,hb1⟩ hu0 hu1).const_mul k
    have hd := da.unique (db.congr_of_eventuallyEq he)
    have hA := mul_ne_zero (ne_of_gt (high_pos a u ⟨ha0.le,ha1⟩ hu0))
      (ne_of_gt (base_pos a u ⟨ha0.le,ha1⟩ hu0 hu1))
    have hB := mul_ne_zero (ne_of_gt (high_pos b u ⟨hb0.le,hb1⟩ hu0))
      (ne_of_gt (base_pos b u ⟨hb0.le,hb1⟩ hu0 hu1))
    have heq := (div_eq_div_iff hA hB).mp (hd.trans (mul_div_assoc k _ _).symm)
    linear_combination (1/3 : ℝ) * heq
  have h1 := poly (1/4) (by norm_num) (by norm_num)
  have h2 := poly (1/2) (by norm_num) (by norm_num)
  have h3 := poly (3/4) (by norm_num) (by norm_num)
  have hc : a-k*b=0 := by nlinarith [h1,h2,h3]
  have hl : a*b-k*a*b=0 := by nlinarith [h1,h2,h3]
  have hk : k=1 := by
    apply mul_right_cancel₀ (mul_ne_zero (ne_of_gt ha0) (ne_of_gt hb0))
    nlinarith [hl]
  constructor
  · rw [hk] at hc
    linarith
  · exact hk

/-- All integer replication comparisons determine the relative weight exactly. -/
theorem ratios_from_integer_panels (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : ∀ m n : ℕ, (m : ℝ)*a ≤ n*b ↔ (m : ℝ)*c ≤ n*d) :
    a/b = c/d := by
  have no_lt (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b)
      (hc : 0 < c) (hd : 0 < d)
      (hh : ∀ m n : ℕ, (m : ℝ)*a ≤ n*b ↔ (m : ℝ)*c ≤ n*d) :
      ¬a/b < c/d := by
    intro hlt
    obtain ⟨q,hqa,hqc⟩ := exists_rat_btwn hlt
    have hq : (0 : ℚ) < q := by
      exact_mod_cast lt_trans (div_pos ha hb) hqa
    have hnum : 0 ≤ q.num := (Rat.num_pos.mpr hq).le
    have hn : (0 : ℝ) < q.den := by exact_mod_cast q.pos
    have hncast : ((q.num.toNat : ℕ) : ℝ) = (q.num : ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg hnum)
    have hrep : (q : ℝ) = (q.num.toNat : ℝ) / q.den := by
      rw [Rat.cast_def, hncast]
    rw [hrep] at hqa hqc
    have hleft := (div_lt_div_iff₀ hb hn).1 hqa
    have hright := (div_lt_div_iff₀ hn hd).1 hqc
    have hm : (q.den : ℝ)*a ≤ q.num.toNat*b := by nlinarith [hleft]
    have hc' := (hh q.den q.num.toNat).1 hm
    nlinarith [hright]
  exact le_antisymm (le_of_not_gt (no_lt c d a b hc hd ha hb
    (fun m n => (h m n).symm))) (le_of_not_gt (no_lt a b c d ha hb hc hd h))

end GeneWeights
