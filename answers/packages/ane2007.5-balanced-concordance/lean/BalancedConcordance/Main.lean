module

public import BalancedConcordance.Defs

set_option autoImplicit false

@[expose] public section

namespace BalancedConcordance

open scoped BigOperators

variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T] {g : ℕ}

private theorem rising_succ (a : ℝ) (n : ℕ) :
    rising a (n + 1) = rising a n * (a + n) := by
  simp [rising, Finset.prod_range_succ]

private theorem rising_pos {a : ℝ} (ha : 0 < a) (n : ℕ) : 0 < rising a n := by
  unfold rising
  exact Finset.prod_pos (fun i _ => by positivity)

private theorem blockWeight_succ (a γ : ℝ) (n : ℕ) :
    blockWeight a γ (n + 1) = blockWeight a γ n * ((a + n) * γ ^ n) := by
  unfold blockWeight
  rw [rising_succ, Nat.choose_succ_succ', Nat.choose_one_right, pow_add]
  ring

omit [Nonempty T] in
private theorem rawWeight_pos {a γ : ℝ} (ha : 0 < a) (hγ : 0 < γ)
    (z : Fin g → T) : 0 < rawWeight a γ z := by
  unfold rawWeight blockWeight
  exact Finset.prod_pos (fun t _ => mul_pos (rising_pos ha _) (pow_pos hγ _))

omit [Nonempty T] in
private theorem rawWeight_factor (a γ : ℝ) (z : Fin g → T) :
    rawWeight a γ z = rawWeight a 1 z * γ ^ agreeingPairs z := by
  unfold rawWeight blockWeight agreeingPairs
  simp only [one_pow, mul_one, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

private theorem massOn_congr {A : Type} [Fintype A] {p q : A → ℝ} {e : A → Prop}
    (h : ∀ x, e x → p x = q x) : massOn p e = massOn q e := by
  classical
  unfold massOn
  exact Finset.sum_congr rfl (fun x _ => by by_cases hx : e x <;> simp [hx, h])

private theorem massOn_mul {A : Type} [Fintype A] (p : A → ℝ) (e : A → Prop) (c : ℝ) :
    massOn (fun x => p x * c) e = massOn p e * c := by
  classical
  simp only [massOn, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun x _ => by by_cases hx : e x <;> simp [hx])

private theorem massOn_pos {A : Type} [Fintype A] {p : A → ℝ} {e : A → Prop}
    (h : ∀ x, e x → 0 ≤ p x) (hex : ∃ x, e x ∧ 0 < p x) : 0 < massOn p e := by
  classical
  obtain ⟨x, hx, hp⟩ := hex
  unfold massOn
  refine lt_of_lt_of_le hp ?_
  convert Finset.single_le_sum (s := (Finset.univ : Finset A))
      (f := fun y => if e y then p y else 0)
      (fun y _ => by by_cases hy : e y <;> simp [hy, h]) (Finset.mem_univ x) using 1
  simp [hx]

private theorem empty_mass {A : Type} [Fintype A] {p : A → ℝ} {e : A → Prop}
    (h : ¬ ∃ x, e x) : massOn p e = 0 := by
  classical
  have hn (x : A) : ¬ e x := fun hx => h ⟨x,hx⟩
  simp [massOn, hn]

omit [Nonempty T] in
private theorem normalizer_pos {a γ : ℝ} (ha : 0 < a) (hγ : 0 < γ)
    (keepLargest : Bool) {h : ℕ × ℕ}
    (hex : ∃ z : Fin g → T, key keepLargest z = h) :
    0 < normalizer (T := T) (g := g) a γ keepLargest h := by
  unfold normalizer
  exact massOn_pos (fun z _ => (rawWeight_pos ha hγ z).le)
    (hex.imp (fun z hz => ⟨hz, rawWeight_pos ha hγ z⟩))

omit [DecidableEq T] in
private theorem prior_base_pos {a : ℝ} (ha : 0 < a) :
    0 < rising (a * Fintype.card T) g := by
  have hT : 0 < (Fintype.card T : ℝ) := by exact_mod_cast Fintype.card_pos
  exact rising_pos (mul_pos ha hT) _

omit [Nonempty T] in
private theorem stratum_factor (a γ : ℝ) (keepLargest : Bool) (h : ℕ × ℕ) :
    massOn (prior (T := T) (g := g) a γ keepLargest) (fun z => key keepLargest z = h) =
      normalizer (T := T) (g := g) a γ keepLargest h * calibration (T := T) (g := g)
        a γ keepLargest h / rising (a * Fintype.card T) g := by
  rw [mul_div_assoc, normalizer, ← massOn_mul]
  apply massOn_congr
  intro z hz
  rw [prior, hz, mul_div_assoc]

omit [Nonempty T] in
theorem preserve_stratum (a γ : ℝ) (ha : 0 < a) (hγ : 0 < γ)
    (keepLargest : Bool) (h : ℕ × ℕ) :
    massOn (prior (T := T) (g := g) a γ keepLargest) (fun z => key keepLargest z = h) =
      massOn (prior (T := T) (g := g) a 1 keepLargest) (fun z => key keepLargest z = h) := by
  by_cases hex : ∃ z : Fin g → T, key keepLargest z = h
  · have hn := normalizer_pos ha hγ keepLargest hex
    have hb := normalizer_pos ha zero_lt_one keepLargest hex
    rw [stratum_factor, stratum_factor]
    unfold calibration
    field_simp [hn.ne', hb.ne']
  · rw [empty_mass hex, empty_mass hex]

theorem dirichlet_ratio_transfer (a β : ℝ) (ha : 0 < a) (hβ : a < β) (u v : ℕ)
    (gap : u + 1 < v) :
    (rising β u / rising a u) * (rising β v / rising a v) <
      (rising β (u+1) / rising a (u+1)) * (rising β (v-1) / rising a (v-1)) := by
  have hbet := ha.trans hβ
  have hv : v = v - 1 + 1 := by omega
  have hstep : (β + (v - 1 : ℕ)) / (a + (v - 1 : ℕ)) < (β + u) / (a + u) := by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
    have hshift : (u : ℝ) < (v - 1 : ℕ) := by exact_mod_cast (show u < v - 1 by omega)
    nlinarith [mul_pos (sub_pos.mpr hβ) (sub_pos.mpr hshift)]
  have hrec (x : ℕ) : rising β (x+1) / rising a (x+1) =
      (rising β x / rising a x) * ((β + x) / (a + x)) := by
    rw [rising_succ, rising_succ, mul_div_mul_comm]
  have hvrec : rising β v / rising a v =
      (rising β (v-1) / rising a (v-1)) * ((β + (v - 1 : ℕ)) / (a + (v - 1 : ℕ))) := by
    conv_lhs => rw [hv]
    exact hrec (v-1)
  have hp : 0 < (rising β u / rising a u) * (rising β (v-1) / rising a (v-1)) :=
    mul_pos (div_pos (rising_pos hbet _) (rising_pos ha _))
      (div_pos (rising_pos hbet _) (rising_pos ha _))
  rw [hvrec, hrec]
  convert mul_lt_mul_of_pos_left hstep hp using 1 <;> ring

private theorem stratum_ratio_pos {a γ : ℝ} (ha : 0 < a) (hγ : 0 < γ)
    (keepLargest : Bool) {h : ℕ × ℕ}
    (hex : ∃ z : Fin g → T, key keepLargest z = h) :
    0 < calibration (T := T) (g := g) a γ keepLargest h /
      rising (a * Fintype.card T) g := by
  unfold calibration
  exact div_pos (div_pos (normalizer_pos ha zero_lt_one keepLargest hex)
    (normalizer_pos ha hγ keepLargest hex)) (prior_base_pos (T := T) (g := g) ha)

private theorem within_stratum_raw (a γ : ℝ) (ha : 0 < a) (hγ : 0 < γ)
    (keepLargest : Bool) (h : ℕ × ℕ) (L : (Fin g → T) → ℝ)
    (event : (Fin g → T) → Prop) (hex : ∃ z : Fin g → T, key keepLargest z = h) :
    within (fun z => prior a γ keepLargest z * L z) event (fun z => key keepLargest z = h) =
    within (fun z => rawWeight a γ z * L z) event (fun z => key keepLargest z = h) := by
  let c := calibration (T := T) (g := g) a γ keepLargest h /
    rising (a * Fintype.card T) g
  have hc : c ≠ 0 := (stratum_ratio_pos ha hγ keepLargest hex).ne'
  have hs (z : Fin g → T) (hz : key keepLargest z = h) :
      prior a γ keepLargest z * L z = (rawWeight a γ z * L z) * c := by
    unfold prior c
    rw [hz]
    ring
  unfold within
  rw [massOn_congr (fun z hz => hs z hz.1), massOn_congr hs, massOn_mul, massOn_mul,
    mul_div_mul_right _ _ hc]

private theorem massOn_join {A : Type} [Fintype A] (p : A → ℝ) (e cond : A → Prop) :
    massOn p (fun x => cond x ∧ e x) + massOn p (fun x => cond x ∧ ¬ e x) =
      massOn p cond := by
  classical
  unfold massOn
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (by intro x _; by_cases hc : cond x <;> by_cases he : e x <;> simp [hc, he])

private theorem within_cross_order {A : Type} [Fintype A] (p q : A → ℝ) (e cond : A → Prop)
    (hp : 0 < massOn p cond) (hq : 0 < massOn q cond)
    (hcross : ∀ x y, cond x → e x → cond y → ¬ e y → p x * q y ≤ q x * p y) :
    within p e cond ≤ within q e cond := by
  classical
  have cross : massOn p (fun x => cond x ∧ e x) * massOn q (fun x => cond x ∧ ¬ e x) ≤
      massOn q (fun x => cond x ∧ e x) * massOn p (fun x => cond x ∧ ¬ e x) := by
    simp only [massOn, Finset.sum_mul]
    simp only [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    apply Finset.sum_le_sum
    intro y _
    by_cases hx : cond x ∧ e x <;> by_cases hy : cond y ∧ ¬ e y
    all_goals simp only [hx, hy, ite_false, zero_mul, mul_zero]
    · exact hcross x y hx.1 hx.2 hy.1 hy.2
    all_goals rfl
  apply (div_le_div_iff₀ hp hq).mpr
  rw [← massOn_join q e cond, ← massOn_join p e cond, mul_add, mul_add, mul_comm
    (massOn p fun x => cond x ∧ e x) (massOn q fun x => cond x ∧ e x)]
  exact add_le_add_right cross _

omit [Nonempty T] in
private theorem raw_cross_order (a δ γ : ℝ) (ha : 0 < a) (hδ : 0 < δ)
    (hdγ : δ ≤ γ) (x y : Fin g → T) (hxy : agreeingPairs y ≤ agreeingPairs x) :
    rawWeight a δ x * rawWeight a γ y ≤ rawWeight a γ x * rawWeight a δ y := by
  have hγ := hδ.trans_le hdγ
  have hpow : (δ / γ) ^ agreeingPairs x ≤ (δ / γ) ^ agreeingPairs y :=
    pow_le_pow_of_le_one (by positivity) ((div_le_one hγ).mpr hdγ) hxy
  have hx : rawWeight a δ x = rawWeight a γ x * (δ / γ) ^ agreeingPairs x := by
    rw [rawWeight_factor a δ, rawWeight_factor a γ, div_pow]
    field_simp [hγ.ne']
  have hy : rawWeight a δ y = rawWeight a γ y * (δ / γ) ^ agreeingPairs y := by
    rw [rawWeight_factor a δ, rawWeight_factor a γ, div_pow]
    field_simp [hγ.ne']
  rw [hx, hy, mul_right_comm, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left hpow
    (mul_nonneg (rawWeight_pos ha hγ x).le (rawWeight_pos ha hγ y).le)

theorem stratum_event_order (a γ δ : ℝ) (ha : 0 < a) (hδ : 0 < δ) (hdγ : δ ≤ γ)
    (keepLargest : Bool) (h : ℕ × ℕ) (L : (Fin g → T) → ℝ)
    (hL : ∀ z, 0 ≤ L z) (pos : ∃ z, key keepLargest z = h ∧ 0 < L z)
    (event : (Fin g → T) → Prop)
    (hSep : ∀ x y, key keepLargest x = h → event x →
      key keepLargest y = h → ¬ event y → agreeingPairs y ≤ agreeingPairs x) :
    within (fun z => prior a δ keepLargest z * L z) event (fun z => key keepLargest z = h) ≤
    within (fun z => prior a γ keepLargest z * L z) event (fun z => key keepLargest z = h) := by
  have hγ := hδ.trans_le hdγ
  have hex : ∃ z, key keepLargest z = h := pos.imp (fun z hx => hx.1)
  rw [within_stratum_raw a δ ha hδ keepLargest h L event hex,
    within_stratum_raw a γ ha hγ keepLargest h L event hex]
  have hm (θ : ℝ) (hθ : 0 < θ) :
      0 < massOn (fun z => rawWeight a θ z * L z) (fun z => key keepLargest z = h) :=
    massOn_pos (fun z _ => mul_nonneg (rawWeight_pos ha hθ z).le (hL z))
      (pos.imp (fun z hz => ⟨hz.1, mul_pos (rawWeight_pos ha hθ z) hz.2⟩))
  apply within_cross_order _ _ _ _ (hm δ hδ) (hm γ hγ)
  intro x y hx hex hy hey
  calc
    _ = (rawWeight a δ x * rawWeight a γ y) * (L x * L y) := by ring
    _ ≤ (rawWeight a γ x * rawWeight a δ y) * (L x * L y) :=
      mul_le_mul_of_nonneg_right (raw_cross_order a δ γ ha hδ hdγ x y (hSep x y hx hex hy hey))
        (mul_nonneg (hL x) (hL y))
    _ = _ := by ring

theorem degree_stochastic_order (a γ δ : ℝ) (ha : 0 < a) (hδ : 0 < δ) (hdγ : δ ≤ γ)
    (keepLargest : Bool) (h : ℕ × ℕ) (L : (Fin g → T) → ℝ)
    (hL : ∀ z, 0 ≤ L z) (pos : ∃ z, key keepLargest z = h ∧ 0 < L z) (d : ℕ) :
    within (fun z => prior a δ keepLargest z * L z) (fun z => d ≤ agreeingPairs z)
        (fun z => key keepLargest z = h) ≤
      within (fun z => prior a γ keepLargest z * L z) (fun z => d ≤ agreeingPairs z)
        (fun z => key keepLargest z = h) := by
  apply stratum_event_order a γ δ ha hδ hdγ keepLargest h L hL pos
  intro x y _ hx _ hy
  omega

omit [Nonempty T] [Fintype T] in
private theorem count_add_locus (z : Fin g → T) (i : Fin g) (t s : T) :
    count (Function.update z i t) s = countOther z i s + if t = s then 1 else 0 := by
  unfold count countOther
  by_cases hts : t = s
  · subst s
    rw [ite_eq_left rfl]
    have h :
        Finset.univ.filter (fun j => Function.update z i t j = t) =
          insert i ((Finset.univ.erase i).filter (fun j => z j = t)) := by
      ext j
      by_cases hj : j = i
      · subst j
        simp
      · simp [hj]
    rw [h, Finset.card_insert_of_notMem]
    simp
  · rw [ite_eq_right hts, add_zero]
    congr 1
    ext j
    by_cases hj : j = i
    · subst j
      simp [hts]
    · simp [hj]

omit [Nonempty T] in
private theorem rawWeight_add_locus (a γ : ℝ) (z : Fin g → T) (i : Fin g) (t : T) :
    rawWeight a γ (Function.update z i t) =
      (∏ s : T, blockWeight a γ (countOther z i s)) *
        ((a + countOther z i t) * γ ^ countOther z i t) := by
  let f (s : T) := blockWeight a γ (count (Function.update z i t) s)
  let f₀ (s : T) := blockWeight a γ (countOther z i s)
  have htail : (∏ s ∈ Finset.univ.erase t, f s) = ∏ s ∈ Finset.univ.erase t, f₀ s := by
    apply Finset.prod_congr rfl
    intro s hs
    have hst : t ≠ s := Ne.symm (Finset.mem_erase.mp hs).1
    simp [f, f₀, count_add_locus, hst]
  change (∏ s : T, f s) = (∏ s : T, f₀ s) * _
  rw [← Finset.prod_erase_mul _ f (Finset.mem_univ t), ← Finset.prod_erase_mul _ f₀ (Finset.mem_univ t), htail]
  have ht : f t = f₀ t * ((a + countOther z i t) * γ ^ countOther z i t) := by
    simp only [f, f₀, count_add_locus, ite_true]
    exact blockWeight_succ a γ _
  rw [ht, mul_assoc]

theorem exact_conditional (a γ : ℝ) (ha : 0 < a) (hγ : 0 < γ) (keepLargest : Bool)
    (z : Fin g → T) (i : Fin g) (L : T → ℝ)
    (_hL : ∀ t, 0 ≤ L t) (_pos : ∃ t, 0 < L t) (t : T) :
    norm (fun s => L s * prior a γ keepLargest (Function.update z i s)) t =
      norm (localWeight a γ keepLargest z i L) t := by
  let c := (∏ s : T, blockWeight a γ (countOther z i s)) / rising (a * Fintype.card T) g
  have hc : c ≠ 0 := (div_pos
    (Finset.prod_pos (fun _ _ => mul_pos (rising_pos ha _) (pow_pos hγ _)))
    (prior_base_pos (T := T) (g := g) ha)).ne'
  have hweight : (fun s => L s * prior a γ keepLargest (Function.update z i s)) =
      fun s => localWeight a γ keepLargest z i L s * c := by
    funext s
    rw [prior, rawWeight_add_locus]
    unfold localWeight c
    ring
  rw [hweight, norm, norm, ← Finset.sum_mul, mul_div_mul_right _ _ hc]

omit [Nonempty T] in
private theorem sum_counts (z : Fin g → T) : (∑ t : T, count z t) = g := by
  simpa [count] using
    (Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin g))
      (Finset.univ : Finset T) z)

omit [Nonempty T] in
private theorem sum_occupied (z : Fin g → T) (f : ℕ → ℕ) (hf : f 0 = 0) :
    (∑ t ∈ Finset.univ.filter (fun s => 0 < count z s), f (count z t)) =
      ∑ t : T, f (count z t) := by
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : 0 < count z t
  · simp [h]
  · simp [Nat.eq_zero_of_not_pos h, hf]

private theorem pair_gap_geometry (x y : ℕ) :
    4 * ((x.choose 2 : ℝ) + y.choose 2) =
      ((x : ℝ) + y)^2 + ((2 * max x y - (x+y) : ℕ) : ℝ)^2 - 2*((x : ℝ)+y) := by
  rw [Nat.cast_choose_two, Nat.cast_choose_two]
  rcases le_total y x with h | h
  · have hsub : x + y ≤ 2*x := by omega
    rw [max_eq_left h, Nat.cast_sub hsub]
    push_cast
    ring
  · have hsub : x + y ≤ 2*y := by omega
    rw [max_eq_right h, Nat.cast_sub hsub]
    push_cast
    ring

omit [Nonempty T] in
theorem two_gap_geometry (z : Fin g → T) (hk : clusters z = 2) :
    4 * (agreeingPairs z : ℝ) = (g : ℝ)^2 + (twoGap z : ℝ)^2 - 2*g := by
  unfold clusters at hk
  obtain ⟨x,y,hxy,hset⟩ := Finset.card_eq_two.mp hk
  have hzero (t : T) (htx : t ≠ x) (hty : t ≠ y) : count z t = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro ht
    have hm : t ∈ Finset.univ.filter (fun s => 0 < count z s) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩
    rw [hset] at hm
    simp [htx,hty] at hm
  have hcount : count z x + count z y = g := by
    have h := sum_occupied z id rfl
    rw [hset, Finset.sum_pair hxy] at h
    exact h.trans (sum_counts z)
  have hdegree : agreeingPairs z = (count z x).choose 2 + (count z y).choose 2 := by
    have h := sum_occupied z (fun n => n.choose 2) (by decide)
    rw [hset, Finset.sum_pair hxy] at h
    exact h.symm
  have hmax : largest z = max (count z x) (count z y) := by
    unfold largest
    apply le_antisymm
    · apply Finset.sup_le
      intro t _
      by_cases htx : t = x
      · simp [htx]
      by_cases hty : t = y
      · simp [hty]
      simp [hzero t htx hty]
    · exact max_le (Finset.le_sup (Finset.mem_univ x)) (Finset.le_sup (Finset.mem_univ y))
  have hc : (count z x : ℝ) + (count z y : ℝ) = g := by exact_mod_cast hcount
  simpa only [hcount, hc, hdegree, twoGap, hmax, Nat.cast_add] using
    pair_gap_geometry (count z x) (count z y)

theorem two_gap_order (a γ δ : ℝ) (ha : 0 < a) (hδ : 0 < δ) (hdγ : δ ≤ γ) (d : ℕ) :
    within (prior (T := T) (g := g) a δ false) (fun z => d ≤ twoGap z)
      (fun z => clusters z = 2) ≤
      within (prior (T := T) (g := g) a γ false) (fun z => d ≤ twoGap z)
        (fun z => clusters z = 2) := by
  by_cases h : ∃ z : Fin g → T, clusters z = 2
  · have hx : ∃ z : Fin g → T, key false z = (2, 0) ∧ 0 < (1 : ℝ) := by
      simpa [key] using h
    have hs := stratum_event_order a γ δ ha hδ hdγ false (2, 0)
      (fun _ : Fin g → T => 1) (fun _ => zero_le_one) hx (fun z => d ≤ twoGap z)
    have hsep (x y : Fin g → T) (hx : key false x = (2, 0)) (he : d ≤ twoGap x)
        (hy : key false y = (2, 0)) (hne : ¬ d ≤ twoGap y) :
        agreeingPairs y ≤ agreeingPairs x := by
      have hgx := two_gap_geometry x (by simpa [key] using hx)
      have hgy := two_gap_geometry y (by simpa [key] using hy)
      have hm : (twoGap y : ℝ) ≤ (twoGap x : ℝ) := by exact_mod_cast (show twoGap y ≤ twoGap x by omega)
      have hp := pow_le_pow_left₀ (Nat.cast_nonneg (twoGap y)) hm 2
      have hreal : (agreeingPairs y : ℝ) ≤ agreeingPairs x := by linarith
      exact_mod_cast hreal
    simpa only [mul_one, key, Bool.false_eq_true, ite_false, Prod.mk.injEq, and_true] using hs hsep
  · unfold within
    rw [empty_mass h, empty_mass h, div_zero, div_zero]

omit [Nonempty T] [Fintype T] in
private theorem count_le_cohort (z : Fin g → T) (t : T) : count z t ≤ g := by
  unfold count
  simpa using Finset.card_filter_le (Finset.univ : Finset (Fin g)) (fun i => z i = t)

omit [Nonempty T] in
private theorem largest_le_cohort (z : Fin g → T) : largest z ≤ g := by
  exact Finset.sup_le (fun t _ => count_le_cohort z t)

omit [Nonempty T] in
theorem minor_gap_geometry (z : Fin g → T) (hk : clusters z = 3) :
    4 * ((agreeingPairs z : ℝ) - ((largest z).choose 2 : ℝ)) =
      ((g : ℝ) - largest z)^2 + (minorGap z : ℝ)^2 -
        2 * ((g : ℝ) - largest z) := by
  let s := Finset.univ.filter (fun t => 0 < count z t)
  have hs : s.card = 3 := hk
  obtain ⟨m, hm, hmmax⟩ := Finset.exists_max_image s (count z)
    (Finset.card_pos.mp (by omega))
  have hs' : (s.erase m).card = 2 := by rw [Finset.card_erase_of_mem hm, hs]
  obtain ⟨x,y,hxy,hset⟩ := Finset.card_eq_two.mp hs'
  have hx : x ∈ s.erase m := by simp [hset]
  have hy : y ∈ s.erase m := by simp [hset]
  have hxne := (Finset.mem_erase.mp hx).1
  have hyne := (Finset.mem_erase.mp hy).1
  have hxmax := hmmax x (Finset.mem_erase.mp hx).2
  have hymax := hmmax y (Finset.mem_erase.mp hy).2
  have hmne : m ∉ ({x,y} : Finset T) := by simp [Ne.symm hxne, Ne.symm hyne]
  have hsupport : s = insert m {x,y} := by rw [← hset, Finset.insert_erase hm]
  have hzero (t : T) (ht : t ∉ s) : count z t = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro hp
    exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
  have hmax : largest z = count z m := by
    unfold largest
    refine le_antisymm (Finset.sup_le (fun t _ => ?_)) (Finset.le_sup (Finset.mem_univ m))
    by_cases ht : t ∈ s
    · exact hmmax t ht
    · simp [hzero t ht]
  have hsecond : secondLargest z = max (count z x) (count z y) := by
    unfold secondLargest
    refine le_antisymm (Finset.sup_le (fun d hd => ?_)) ?_
    · have hc := (Finset.mem_filter.mp hd).2
      by_contra! hl
      change max (count z x) (count z y) < d at hl
      have hsub : Finset.univ.filter (fun t => d ≤ count z t) ⊆ ({m} : Finset T) := by
        intro t ht
        have htd := (Finset.mem_filter.mp ht).2
        have hp : 0 < count z t := by omega
        have hts : t ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩
        rw [hsupport] at hts
        simp only [Finset.mem_insert, Finset.mem_singleton] at hts ⊢
        rcases hts with h | h | h
        · exact h
        · subst t
          omega
        · subst t
          omega
      have hcard := Finset.card_le_card hsub
      simp at hcard
      omega
    · change id (max (count z x) (count z y)) ≤ _
      apply Finset.le_sup
      apply Finset.mem_filter.mpr
      have hbound := max_le (count_le_cohort z x) (count_le_cohort z y)
      refine ⟨Finset.mem_range.mpr (by omega), ?_⟩
      apply Finset.one_lt_card.mpr
      have hm' : m ∈ Finset.univ.filter (fun t => max (count z x) (count z y) ≤ count z t) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, max_le hxmax hymax⟩
      rcases le_total (count z y) (count z x) with h | h
      · exact ⟨m,hm',x,Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [h]⟩,Ne.symm hxne⟩
      · exact ⟨m,hm',y,Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [max_eq_right h]⟩,Ne.symm hyne⟩
  have hcount : count z m + (count z x + count z y) = g := by
    have h := sum_occupied z id rfl
    change (∑ t ∈ s, id (count z t)) = _ at h
    rw [hsupport, Finset.sum_insert hmne, Finset.sum_pair hxy] at h
    exact h.trans (sum_counts z)
  have hdegree : agreeingPairs z =
      (count z m).choose 2 + ((count z x).choose 2 + (count z y).choose 2) := by
    have h := sum_occupied z (fun n => n.choose 2) (by decide)
    change (∑ t ∈ s, (count z t).choose 2) = _ at h
    rw [hsupport, Finset.sum_insert hmne, Finset.sum_pair hxy] at h
    exact h.symm
  have hgap : minorGap z = 2 * max (count z x) (count z y) - (count z x + count z y) := by
    unfold minorGap
    rw [hmax, hsecond]
    omega
  have hc : (count z x : ℝ) + count z y = (g : ℝ) - count z m := by
    have hrc : (count z m : ℝ) + ((count z x : ℝ) + count z y) = g := by exact_mod_cast hcount
    linarith
  rw [hdegree, hmax, hgap]
  push_cast
  rw [add_sub_cancel_left]
  simpa only [hc] using pair_gap_geometry (count z x) (count z y)

private theorem prior_pos {a γ : ℝ} (ha : 0 < a) (hγ : 0 < γ)
    (keepLargest : Bool) (z : Fin g → T) : 0 < prior a γ keepLargest z := by
  unfold prior
  rw [mul_div_assoc]
  exact mul_pos (rawWeight_pos ha hγ z)
    (stratum_ratio_pos ha hγ keepLargest ⟨z,rfl⟩)

omit [Nonempty T] in
private theorem mass_partition_three (p : (Fin g → T) → ℝ) (e : (Fin g → T) → Prop) :
    (∑ m ∈ Finset.range (g+1), massOn p (fun z => key true z = (3,m) ∧ e z)) =
    massOn p (fun z => clusters z = 3 ∧ e z) := by
  classical
  unfold massOn
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  by_cases h : clusters z = 3 ∧ e z
  · rw [ite_eq_left h]
    rw [Finset.sum_eq_single_of_mem (largest z) (Finset.mem_range.mpr (by have := largest_le_cohort z; omega))]
    · simp [key, h.1, h.2]
    · intro m _ hm
      simp [key, hm.symm]
  · have hn (m : ℕ) : ¬(key true z = (3,m) ∧ e z) := by
      intro hz
      exact h ⟨congrArg Prod.fst hz.1, hz.2⟩
    simp [hn,h]

theorem minor_gap_order (a γ δ : ℝ) (ha : 0 < a) (hδ : 0 < δ) (hdγ : δ ≤ γ) (d : ℕ) :
    within (prior (T := T) (g := g) a δ true) (fun z => d ≤ minorGap z)
      (fun z => clusters z = 3) ≤
      within (prior (T := T) (g := g) a γ true) (fun z => d ≤ minorGap z)
        (fun z => clusters z = 3) := by
  have hγ := hδ.trans_le hdγ
  let p := prior (T := T) (g := g) a δ true
  let q := prior (T := T) (g := g) a γ true
  have hmass (m : ℕ) : massOn p (fun z => key true z = (3,m)) =
      massOn q (fun z => key true z = (3,m)) :=
    (preserve_stratum a δ ha hδ true (3,m)).trans (preserve_stratum a γ ha hγ true (3,m)).symm
  have hlocal (m : ℕ) : massOn p (fun z => key true z = (3,m) ∧ d ≤ minorGap z) ≤
      massOn q (fun z => key true z = (3,m) ∧ d ≤ minorGap z) := by
    by_cases h : ∃ z : Fin g → T, key true z = (3,m)
    · have hsep (x y : Fin g → T) (hx : key true x = (3,m)) (he : d ≤ minorGap x)
          (hy : key true y = (3,m)) (hne : ¬ d ≤ minorGap y) :
          agreeingPairs y ≤ agreeingPairs x := by
        have hxm : largest x = m := congrArg Prod.snd hx
        have hym : largest y = m := congrArg Prod.snd hy
        have hgx := minor_gap_geometry x (congrArg Prod.fst hx)
        have hgy := minor_gap_geometry y (congrArg Prod.fst hy)
        rw [hxm] at hgx
        rw [hym] at hgy
        have hm : (minorGap y : ℝ) ≤ (minorGap x : ℝ) := by exact_mod_cast (show minorGap y ≤ minorGap x by omega)
        have hp := pow_le_pow_left₀ (Nat.cast_nonneg (minorGap y)) hm 2
        have hreal : (agreeingPairs y : ℝ) ≤ agreeingPairs x := by linarith
        exact_mod_cast hreal
      have hcond := stratum_event_order a γ δ ha hδ hdγ true (3,m)
        (fun _ : Fin g → T => 1) (fun _ => zero_le_one) (h.imp (fun z hz => ⟨hz, zero_lt_one⟩))
        (fun z => d ≤ minorGap z) hsep
      simp only [mul_one, within] at hcond
      change massOn p _ / massOn p _ ≤ massOn q _ / massOn q _ at hcond
      rw [hmass] at hcond
      have hpos : 0 < massOn q (fun z => key true z = (3,m)) :=
        massOn_pos (fun z _ => (prior_pos ha hγ true z).le) (h.imp (fun z hz => ⟨hz,prior_pos ha hγ true z⟩))
      exact (div_le_div_iff_of_pos_right hpos).mp hcond
    · have hn : ¬ ∃ z : Fin g → T, key true z = (3,m) ∧ d ≤ minorGap z :=
        fun hz => h (hz.imp (fun z hz => hz.1))
      rw [empty_mass hn, empty_mass hn]
  have hdenom : massOn p (fun z => clusters z = 3) = massOn q (fun z => clusters z = 3) := by
    have hp := mass_partition_three p (fun _ => True)
    have hq := mass_partition_three q (fun _ => True)
    simp only [and_true] at hp hq
    rw [← hp, ← hq]
    exact Finset.sum_congr rfl (fun m _ => hmass m)
  have hnum : massOn p (fun z => clusters z = 3 ∧ d ≤ minorGap z) ≤
      massOn q (fun z => clusters z = 3 ∧ d ≤ minorGap z) := by
    rw [← mass_partition_three, ← mass_partition_three]
    exact Finset.sum_le_sum (fun m _ => hlocal m)
  have hnonneg : 0 ≤ massOn q (fun z => clusters z = 3) := by
    classical
    unfold massOn
    exact Finset.sum_nonneg (fun z _ => by split <;> first | exact (prior_pos ha hγ true z).le | rfl)
  unfold within
  change massOn p _ / massOn p _ ≤ massOn q _ / massOn q _
  rw [hdenom]
  exact div_le_div_of_nonneg_right hnum hnonneg

end BalancedConcordance
