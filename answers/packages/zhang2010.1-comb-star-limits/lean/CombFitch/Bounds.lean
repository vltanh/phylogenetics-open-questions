import CombFitch.Finite

namespace CombFitch

theorem valid_nil : Valid [] := by simp [Valid]

theorem valid_cons {x : ℝ} {xs : List ℝ} (h : Valid (x :: xs)) :
    (0 ≤ x ∧ x ≤ 1) ∧ Valid xs := by
  simpa [Valid] using h

theorem replicate_valid (x : ℝ) (m : ℕ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Valid (List.replicate m x) := by
  induction m with
  | zero => exact valid_nil
  | succ m ih => simpa [List.replicate_succ, Valid] using And.intro (And.intro h0 h1) ih

theorem factor_bounds (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    0 ≤ factor x ∧ factor x ≤ 1 / 4 := by
  have hsq : x ^ 2 ≤ 1 := by nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
  dsimp [factor]
  constructor <;> nlinarith [sq_nonneg x]

theorem gain_bounds (xs : List ℝ) (h : Valid xs) : 1 ≤ gain xs ∧ gain xs ≤ 4 / 3 := by
  induction xs with
  | nil => norm_num [gain]
  | cons x xs ih =>
      obtain ⟨hx, ht⟩ := valid_cons h
      obtain ⟨hl, hu⟩ := ih ht
      obtain ⟨hq0, hq1⟩ := factor_bounds x hx.1 hx.2
      have hp0 : 0 ≤ factor x * gain xs := mul_nonneg hq0 (by linarith)
      have hp1 := mul_le_mul hq1 hu (by linarith : 0 ≤ gain xs) (by norm_num : (0:ℝ) ≤ 1/4)
      simp only [gain]
      constructor <;> nlinarith

theorem defect_bounds (xs : List ℝ) (h : Valid xs) :
    0 ≤ defect xs ∧ defect xs ≤ 1 / 3 := by
  have hg := gain_bounds xs h
  dsimp [defect]
  constructor <;> linarith

theorem defect_step (x : ℝ) (xs : List ℝ) :
    defect (x :: xs) = defect xs / 4 + x ^ 2 * gain xs / 4 := by
  simp only [defect, gain, factor]
  ring

theorem selected_length (a : ℕ → ℝ) (n : ℕ) : (selected a n).length = n / 2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      cases n with
      | zero => simp [selected]
      | succ n =>
          cases n with
          | zero => simp [selected]
          | succ k =>
              have hk := ih k (by omega)
              simp only [selected, List.length_cons, hk]
              omega

theorem pathProduct_bounds (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (n : ℕ) :
    0 ≤ pathProduct a n ∧ pathProduct a n ≤ 1 := by
  induction n with
  | zero => norm_num [pathProduct]
  | succ n ih =>
      simp only [pathProduct]
      constructor
      · exact mul_nonneg (ha n).1 ih.1
      · nlinarith [mul_nonneg (sub_nonneg.mpr (ha n).2) ih.1]

theorem selected_valid (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (n : ℕ) :
    Valid (selected a n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      cases n with
      | zero => exact valid_nil
      | succ n =>
          cases n with
          | zero => exact valid_nil
          | succ k =>
              have hk := ih k (by omega)
              have hp := pathProduct_bounds a ha (k + 1)
              simpa [selected, Valid] using And.intro hp hk

/-- Sharp geometric weighting of every selected internal correlation. -/
theorem defect_energy (xs : List ℝ) (h : Valid xs) :
    (1 / 4 : ℝ) ^ xs.length / 3 + energy xs / 4 ≤ defect xs ∧
    defect xs ≤ (1 / 4 : ℝ) ^ xs.length / 3 + energy xs / 3 := by
  induction xs with
  | nil => norm_num [gain, defect, energy]
  | cons x xs ih =>
      obtain ⟨hx, ht⟩ := valid_cons h
      obtain ⟨hil, hiu⟩ := ih ht
      obtain ⟨hgl, hgu⟩ := gain_bounds xs ht
      have hl := mul_le_mul_of_nonneg_left hgl (sq_nonneg x)
      have hu := mul_le_mul_of_nonneg_left hgu (sq_nonneg x)
      rw [defect_step]
      simp only [List.length_cons, energy, pow_succ]
      constructor <;> nlinarith

theorem coord_tail (xs : List ℝ) (j : ℕ) : coord xs.tail j = coord xs (j + 1) := by
  cases xs <;> simp [coord]

theorem prefix_tail (xs : List ℝ) (j m : ℕ) :
    prefixEnergy xs.tail j m = prefixEnergy xs (j + 1) m := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih => simp only [prefixEnergy, coord_tail, ih]

theorem valid_tail (xs : List ℝ) (h : Valid xs) : Valid xs.tail := by
  cases xs with
  | nil => exact h
  | cons x xs => exact (valid_cons h).2

theorem defect_tail_step (xs : List ℝ) (h : Valid xs) :
    defect xs ≤ defect xs.tail / 4 + coord xs 0 ^ 2 / 3 := by
  cases xs with
  | nil => norm_num [defect, gain, coord]
  | cons x xs =>
      have hu := (gain_bounds xs (valid_cons h).2).2
      have hm := mul_le_mul_of_nonneg_left hu (sq_nonneg x)
      simp only [List.tail_cons, coord, defect_step]
      nlinarith

theorem prefix_bound (xs : List ℝ) (h : Valid xs) (m : ℕ) :
    defect xs ≤ (1 / 4 : ℝ) ^ m / 3 + prefixEnergy xs 0 m / 3 := by
  induction m generalizing xs with
  | zero => simpa [prefixEnergy] using (defect_bounds xs h).2
  | succ m ih =>
      have hi := ih xs.tail (valid_tail xs h)
      have hs := defect_tail_step xs h
      rw [prefix_tail] at hi
      simp only [prefixEnergy, pow_succ]
      nlinarith

theorem coord_defect (xs : List ℝ) (h : Valid xs) (j : ℕ) :
    coord xs j ^ 2 ≤ (4 : ℝ) ^ (j + 1) * defect xs := by
  induction j generalizing xs with
  | zero =>
      cases xs with
      | nil => norm_num [coord, defect, gain]
      | cons x xs =>
          have hb := gain_bounds xs (valid_cons h).2
          have hd := (defect_bounds xs (valid_cons h).2).1
          have hm := mul_le_mul_of_nonneg_left hb.1 (sq_nonneg x)
          simp only [coord, pow_one, defect_step]
          nlinarith
  | succ j ih =>
      cases xs with
      | nil =>
          have hp : (1 : ℝ) ≤ 4 ^ (j + 1) := one_le_pow₀ (by norm_num)
          simp only [pow_succ] at hp
          simp only [coord, defect, gain, pow_succ]
          nlinarith
      | cons x xs =>
          have ht := (valid_cons h).2
          have hi := ih xs ht
          have hg := (gain_bounds xs ht).1
          have hm : 0 ≤ x ^ 2 * gain xs := mul_nonneg (sq_nonneg x) (by linarith)
          have hp : 0 ≤ (4 : ℝ) ^ (j + 1) := by positivity
          have he : defect xs ≤ 4 * defect (x :: xs) := by rw [defect_step]; nlinarith
          have hh := mul_le_mul_of_nonneg_left he hp
          simp only [pow_succ] at hi hh
          simp only [coord, pow_succ]
          nlinarith

theorem gain_le_constant (xs : List ℝ) (x : ℝ) (h : Valid xs)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hl : ∀ u ∈ xs, x ≤ u) :
    gain xs ≤ gain (List.replicate xs.length x) := by
  induction xs with
  | nil => rfl
  | cons u xs ih =>
      obtain ⟨hu, ht⟩ := valid_cons h
      have hux : x ≤ u := hl u (by simp)
      have hlt : ∀ v ∈ xs, x ≤ v := by intro v hv; exact hl v (by simp [hv])
      have hi := ih ht hlt
      have hq0 := (factor_bounds u hu.1 hu.2).1
      have hq : factor u ≤ factor x := by
        have hm := mul_nonneg (sub_nonneg.mpr hux) (show 0 ≤ u + x by linarith)
        dsimp [factor]; nlinarith
      have hg := (gain_bounds xs ht).1
      have hgc := (gain_bounds (List.replicate xs.length x) (replicate_valid x _ hx0 hx1)).1
      have h1 := mul_le_mul_of_nonneg_left hi hq0
      have h2 := mul_le_mul_of_nonneg_right hq (show 0 ≤ gain (List.replicate xs.length x) by linarith)
      simp only [List.length_cons, List.replicate_succ, gain]
      linarith

theorem gain_ge_constant (xs : List ℝ) (y : ℝ) (h : Valid xs)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hu : ∀ u ∈ xs, u ≤ y) :
    gain (List.replicate xs.length y) ≤ gain xs := by
  induction xs with
  | nil => rfl
  | cons u xs ih =>
      obtain ⟨hx, ht⟩ := valid_cons h
      have huy := hu u (by simp)
      have hut : ∀ v ∈ xs, v ≤ y := by intro v hv; exact hu v (by simp [hv])
      have hi := ih ht hut
      have hq0 := (factor_bounds y hy0 hy1).1
      have hq : factor y ≤ factor u := by
        have hm := mul_nonneg (sub_nonneg.mpr huy) (show 0 ≤ y + u by linarith)
        dsimp [factor]; nlinarith
      have hg := (gain_bounds xs ht).1
      have h1 := mul_le_mul_of_nonneg_left hi hq0
      have h2 := mul_le_mul_of_nonneg_right hq (show 0 ≤ gain xs by linarith)
      simp only [List.length_cons, List.replicate_succ, gain]
      linarith

theorem gain_minimum_iff (x : ℝ) (xs : List ℝ) (h : Valid (x :: xs)) :
    gain (x :: xs) = 1 ↔ x = 1 := by
  obtain ⟨hx, ht⟩ := valid_cons h
  have hg := (gain_bounds xs ht).1
  have hq0 := (factor_bounds x hx.1 hx.2).1
  constructor
  · intro he
    have hm : factor x * gain xs = 0 := by dsimp [gain] at he; linarith
    have hq : factor x = 0 := by
      rcases mul_eq_zero.mp hm with hq | hg0
      · exact hq
      · linarith
    dsimp [factor] at hq
    have hp : (1 - x) * (1 + x) = 0 := by nlinarith
    rcases mul_eq_zero.mp hp with hp | hp <;> linarith
  · intro he; subst x; norm_num [gain, factor]

theorem gain_maximum_iff (xs : List ℝ) (x : ℝ) (h : Valid xs)
    (hx0 : 0 ≤ x) (hx1 : x < 1) (hl : ∀ u ∈ xs, x ≤ u) :
    gain xs = gain (List.replicate xs.length x) ↔ ∀ u ∈ xs, u = x := by
  induction xs with
  | nil => simp
  | cons u xs ih =>
      obtain ⟨hu, ht⟩ := valid_cons h
      have hux : x ≤ u := hl u (by simp)
      have hlt : ∀ v ∈ xs, x ≤ v := by intro v hv; exact hl v (by simp [hv])
      have hi := ih ht hlt
      have htail := gain_le_constant xs x ht hx0 hx1.le hlt
      have hgb := (gain_bounds xs ht).1
      have hq : factor u ≤ factor x := by
        have hm := mul_nonneg (sub_nonneg.mpr hux) (show 0 ≤ u + x by linarith)
        dsimp [factor]; nlinarith
      have hxp : 0 < factor x := by
        dsimp [factor]
        have : x ^ 2 < 1 := by nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hx1.le)]
        positivity
      constructor
      · intro he
        simp only [List.length_cons, List.replicate_succ, gain] at he
        have ht0 : 0 ≤ factor x * (gain (List.replicate xs.length x) - gain xs) :=
          mul_nonneg hxp.le (sub_nonneg.mpr htail)
        have hd0 : 0 ≤ (factor x - factor u) * gain xs :=
          mul_nonneg (sub_nonneg.mpr hq) (by linarith)
        have hprod : (factor x - factor u) * gain xs = 0 := by nlinarith
        have hfac : factor u = factor x := by
          rcases mul_eq_zero.mp hprod with hprod | hprod <;> linarith
        have hue : u = x := by
          by_contra hne
          have hut : x < u := lt_of_le_of_ne hux (Ne.symm hne)
          have hm : 0 < (u - x) * (u + x) := mul_pos (sub_pos.mpr hut) (by linarith)
          dsimp [factor] at hfac
          nlinarith
        have hp : factor x * (gain xs - gain (List.replicate xs.length x)) = 0 := by
          rw [hfac] at he
          nlinarith
        have hte : gain xs = gain (List.replicate xs.length x) := by
          rcases mul_eq_zero.mp hp with hp | hp <;> linarith
        have htall := hi.mp hte
        intro v hv
        rcases List.mem_cons.mp hv with hv | hv
        · exact hv.trans hue
        · exact htall v hv
      · intro hall
        have hue : u = x := hall u (by simp)
        have htall : ∀ v ∈ xs, v = x := by intro v hv; exact hall v (by simp [hv])
        have hte := hi.mpr htall
        simp only [List.length_cons, List.replicate_succ, gain, hue, hte]

theorem power_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (m : ℕ) : a ^ m ≤ b ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
      simpa only [pow_succ] using mul_le_mul ih hab ha (pow_nonneg (le_trans ha hab) m)

theorem constant_defect_bound (x : ℝ) (m : ℕ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    defect (List.replicate m x) ≤ 4 * x ^ 2 / 9 + 4 / 3 * (1 / 4 : ℝ) ^ (m + 1) := by
  have hq := factor_bounds x hx0 hx1
  have hp := power_mono hq.1 hq.2 (m + 1)
  have hd : 0 < 3 + x ^ 2 := by positivity
  have hid : defect (List.replicate m x) =
      4 * (x ^ 2 + 3 * factor x ^ (m + 1)) / (3 * (3 + x ^ 2)) := by
    rw [defect, gain_replicate, geometric_closed]
    field_simp [ne_of_gt hd]
    ring
  rw [hid]
  apply (div_le_iff₀ (by positivity : 0 < 3 * (3 + x ^ 2))).2
  have hm0 : 0 ≤ (1 / 4 : ℝ) ^ (m + 1) * x ^ 2 := mul_nonneg (by positivity) (sq_nonneg x)
  nlinarith [sq_nonneg (x ^ 2)]

/-- Uniform in leaf number; a finite-duration speciation burst is a special case. -/
theorem burst_bound (xs : List ℝ) (y : ℝ) (h : Valid xs)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hu : ∀ u ∈ xs, u ≤ y) :
    0 ≤ defect xs ∧ defect xs ≤ 4 * y ^ 2 / 9 + 4 / 3 * (1 / 4 : ℝ) ^ (xs.length + 1) := by
  have hc := gain_ge_constant xs y h hy0 hy1 hu
  have hb := constant_defect_bound y xs.length hy0 hy1
  constructor
  · exact (defect_bounds xs h).1
  · dsimp [defect] at hb ⊢; linarith

theorem finite_error_bound (x : ℝ) (n : ℕ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ (1 / 2 + 2 * x / 3) - accuracy (collapsedLaw x n) ∧
    (1 / 2 + 2 * x / 3) - accuracy (collapsedLaw x n) ≤
      2 * x ^ 3 / 9 + 2 * x / 3 * (1 / 4 : ℝ) ^ (n / 2 + 1) := by
  have hv := replicate_valid x (n / 2) hx0 hx1
  have h0 := (defect_bounds (List.replicate (n / 2) x) hv).1
  have hb := constant_defect_bound x (n / 2) hx0 hx1
  have hid : (1 / 2 + 2 * x / 3) - accuracy (collapsedLaw x n) =
      x / 2 * defect (List.replicate (n / 2) x) := by
    rw [accuracy_bias _ (collapsed_total x n), collapsed_geometric, defect, gain_replicate]
    ring
  rw [hid]
  constructor
  · exact mul_nonneg (by positivity) h0
  · have hh := mul_le_mul_of_nonneg_left hb (show 0 ≤ x / 2 by positivity)
    nlinarith

end CombFitch
