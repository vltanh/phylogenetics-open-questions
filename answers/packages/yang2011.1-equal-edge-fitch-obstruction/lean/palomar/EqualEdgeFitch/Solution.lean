import Mathlib

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 3200
set_option maxHeartbeats 1800000
set_option Elab.async false

namespace EqualEdgeFitchChallenge

abbrev Key := Fin 7 × Fin 7

def maxLabel (w : List ℕ) : ℕ := w.foldl max 0

def patterns : ℕ → List (List ℕ)
  | 0 => [[0]]
  | n + 1 => (patterns n).flatMap fun w =>
      (List.range (maxLabel w + 2)).map fun a => w ++ [a]

@[irreducible] def histories : Finset (List ℕ) := (patterns 6).toFinset

def edges : List (ℕ × ℕ) := [(0,1), (0,2), (1,3), (1,4), (2,5), (2,6)]

def changes (w : List ℕ) : ℕ :=
  (edges.filter fun e => decide (w.getD e.1 0 ≠ w.getD e.2 0)).length

def fitch (a b : Finset ℕ) : Finset ℕ :=
  if (a ∩ b).Nonempty then a ∩ b else a ∪ b

def rootSet (w : List ℕ) : Finset ℕ :=
  fitch (fitch {w.getD 3 0} {w.getD 4 0})
        (fitch {w.getD 5 0} {w.getD 6 0})

/-- Twelve times the success probability under uniform root tie breaking. -/
def score (w : List ℕ) : ℕ :=
  if 0 ∈ rootSet w then 12 / (rootSet w).card else 0

def key (w : List ℕ) : Key :=
  (⟨maxLabel w % 7, Nat.mod_lt _ (by decide)⟩,
   ⟨changes w % 7, Nat.mod_lt _ (by decide)⟩)

/-- Ordered choices of distinct nonroot colours. It vanishes if too many are used. -/
def multiplicity (r k : ℕ) : ℕ := ∏ j ∈ Finset.range k, (r - (j + 1))

def weight (r : ℕ) (q p : ℝ) (w : List ℕ) : ℝ :=
  (multiplicity r (maxLabel w) : ℝ) * q ^ (6 - changes w) * p ^ changes w

def mass (r : ℕ) (q p : ℝ) : ℝ := ∑ w ∈ histories, weight r q p w

def accuracyRaw (r : ℕ) (q p : ℝ) : ℝ :=
  ∑ w ∈ histories, (score w : ℝ) / 12 * weight r q p w

def conservation (r : ℝ) (x : ℝ) : ℝ := (1 + (r - 1) * x) / r

def substitution (r : ℝ) (x : ℝ) : ℝ := (1 - x) / r

def accuracy (r : ℕ) (x : ℝ) : ℝ :=
  accuracyRaw r (conservation r x) (substitution r x)

/-- Retain one of the four leaves, two equal edges from the root. -/
def singleLeaf (r : ℝ) (x : ℝ) : ℝ :=
  conservation r x ^ 2 + (r - 1) * substitution r x ^ 2

def histogram (a : Key) : ℕ :=
  ∑ w ∈ histories, if key w = a then score w else 0

def massHistogram (a : Key) : ℕ :=
  ∑ w ∈ histories, if key w = a then 1 else 0

def scoreRows : List (List ℕ) :=
  [[12,0,0,0,0,0,0],
   [0,60,84,72,84,60,12],
   [0,0,88,188,300,284,220],
   [0,0,0,44,176,236,324],
   [0,0,0,0,12,48,120],
   [0,0,0,0,0,0,12],
   [0,0,0,0,0,0,0]]

def massRows : List (List ℕ) :=
  [[1,0,0,0,0,0,0],
   [0,6,15,20,15,6,1],
   [0,0,15,60,105,90,31],
   [0,0,0,20,90,150,90],
   [0,0,0,0,15,60,65],
   [0,0,0,0,0,6,15],
   [0,0,0,0,0,0,1]]

def scoreTable (a : Key) : ℕ := (scoreRows.getD a.1.val []).getD a.2.val 0

def massTable (a : Key) : ℕ := (massRows.getD a.1.val []).getD a.2.val 0

def falling (r : ℝ) (k : Fin 7) : ℝ :=
  match k.val with
  | 0 => 1
  | 1 => r - 1
  | 2 => (r - 1) * (r - 2)
  | 3 => (r - 1) * (r - 2) * (r - 3)
  | 4 => (r - 1) * (r - 2) * (r - 3) * (r - 4)
  | 5 => (r - 1) * (r - 2) * (r - 3) * (r - 4) * (r - 5)
  | _ => (r - 1) * (r - 2) * (r - 3) * (r - 4) * (r - 5) * (r - 6)

def cubic (r x : ℝ) : ℝ :=
  -2 * (r - 2)^2 * x^3 + 6 * (r - 1) * (r - 2) * x^2
  - r * (r - 5) * x + 5 * r - 4

def deficit (r : ℝ) : ℝ :=
  11 * (r - 1) * (37*r^2 - 4576*r + 3388) / (4478976*r^3)

def alphabetLimit : ℝ := 407 / 4478976

private theorem patterns_nodup (n : ℕ) : (patterns n).Nodup := by
  induction n with
  | zero => simp [patterns]
  | succ n ih =>
    rw [patterns, List.nodup_flatMap]
    constructor
    · intro w _
      exact List.nodup_range.map (fun a b h => by simpa using h)
    · refine ih.imp ?_
      intro w v hne l hw hv
      obtain ⟨a, _, ha⟩ := List.mem_map.mp hw
      obtain ⟨b, _, hb⟩ := List.mem_map.mp hv
      exact hne (List.append_inj_left' (ha.trans hb.symm) rfl)

/-- The generator enumerates Bell(7) canonical equality patterns, without duplicates. -/
theorem history_count : histories.card = 877 ∧ (patterns 6).Nodup := by
  refine ⟨?_, patterns_nodup 6⟩
  rw [histories, List.toFinset_card_of_nodup (patterns_nodup 6)]
  decide +kernel

theorem pattern_bounds : ∀ w ∈ histories,
    w.length = 7 ∧ maxLabel w < 7 ∧ changes w < 7 ∧
    0 < (rootSet w).card ∧ (rootSet w).card ≤ 4 := by
  simp only [histories, List.mem_toFinset]
  decide +kernel

/-- No integer truncation is hidden in the tie payoff. -/
theorem payoff_exact : ∀ w ∈ histories,
    (score w : ℚ) / 12 =
      if 0 ∈ rootSet w then 1 / ((rootSet w).card : ℚ) else 0 := by
  intro w hw
  obtain ⟨hp, hu⟩ := (pattern_bounds w hw).2.2.2
  unfold score
  split
  · interval_cases (rootSet w).card <;> norm_num
  · norm_num

theorem score_histogram_exact : ∀ a : Key, histogram a = scoreTable a := by
  simp only [histogram, histories, List.sum_toFinset _ (patterns_nodup 6)]
  decide +kernel

theorem mass_histogram_exact : ∀ a : Key, massHistogram a = massTable a := by
  simp only [massHistogram, histories, List.sum_toFinset _ (patterns_nodup 6)]
  decide +kernel

lemma weight_key (r : ℕ) (q p : ℝ) (w : List ℕ) (hw : w ∈ histories) :
    weight r q p w = (multiplicity r (key w).1.val : ℝ) *
      q ^ (6 - (key w).2.val) * p ^ (key w).2.val := by
  have hb := pattern_bounds w hw
  simp [weight, key, Nat.mod_eq_of_lt hb.2.1, Nat.mod_eq_of_lt hb.2.2.1]

/-- Regrouping is over actual Fitch payoffs of canonical vertex histories. -/
theorem accuracy_grouped (r : ℕ) (q p : ℝ) :
    accuracyRaw r q p =
      (∑ a : Key, (histogram a : ℝ) * (multiplicity r a.1.val : ℝ) *
        q ^ (6 - a.2.val) * p ^ a.2.val) / 12 := by
  let g : Key → ℝ := fun a => (multiplicity r a.1.val : ℝ) *
    q ^ (6 - a.2.val) * p ^ a.2.val
  have hsum : (∑ a : Key, (histogram a : ℝ) * g a) =
      ∑ w ∈ histories, (score w : ℝ) * g (key w) := by
    simp only [histogram, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero,
      Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp
  calc
    accuracyRaw r q p =
        (∑ w ∈ histories, (score w : ℝ) * g (key w)) / 12 := by
          unfold accuracyRaw
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro w hw
          dsimp [g]
          rw [← weight_key r q p w hw]
          ring
    _ = (∑ a : Key, (histogram a : ℝ) * g a) / 12 := by rw [hsum]
    _ = _ := by congr 1; apply Finset.sum_congr rfl; intro a ha; dsimp [g]; ring

theorem mass_grouped (r : ℕ) (q p : ℝ) :
    mass r q p = ∑ a : Key, (massHistogram a : ℝ) *
      (multiplicity r a.1.val : ℝ) * q ^ (6 - a.2.val) * p ^ a.2.val := by
  let g : Key → ℝ := fun a => (multiplicity r a.1.val : ℝ) *
    q ^ (6 - a.2.val) * p ^ a.2.val
  have hsum : (∑ a : Key, (massHistogram a : ℝ) * g a) =
      ∑ w ∈ histories, g (key w) := by
    simp only [massHistogram, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero,
      Nat.cast_one, Finset.sum_mul, ite_mul, zero_mul, one_mul]
    rw [Finset.sum_comm]
    simp
  calc
    mass r q p = ∑ w ∈ histories, g (key w) := by
      unfold mass
      apply Finset.sum_congr rfl
      intro w hw
      exact weight_key r q p w hw
    _ = ∑ a : Key, (massHistogram a : ℝ) * g a := hsum.symm
    _ = _ := by apply Finset.sum_congr rfl; intro a ha; dsimp [g]; ring

lemma multiplicity_polynomial (r : ℕ) (hr : 2 ≤ r) (k : Fin 7) :
    (multiplicity r k.val : ℝ) = falling r k := by
  by_cases hl : 7 ≤ r
  · have h1 : 1 ≤ r := by omega
    have h2 : 2 ≤ r := by omega
    have h3 : 3 ≤ r := by omega
    have h4 : 4 ≤ r := by omega
    have h5 : 5 ≤ r := by omega
    have h6 : 6 ≤ r := by omega
    fin_cases k <;>
      norm_num [multiplicity, falling, Finset.prod_range_succ,
        Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_sub h3,
        Nat.cast_sub h4, Nat.cast_sub h5, Nat.cast_sub h6] <;> ring
  · have hu : r ≤ 6 := by omega
    interval_cases r <;> fin_cases k <;> norm_num [multiplicity, falling]

lemma mass_polynomial (r q p : ℝ) :
    (∑ a : Key, (massTable a : ℝ) * falling r a.1 *
      q ^ (6 - a.2.val) * p ^ a.2.val) = (q + (r-1)*p)^6 := by
  norm_num [Fintype.sum_prod_type, Fin.sum_univ_succ, massTable, massRows, falling]
  ring

theorem normalized_mass (r : ℕ) (hr : 2 ≤ r) (q p : ℝ)
    (hn : q + ((r : ℝ)-1)*p = 1) : mass r q p = 1 := by
  rw [mass_grouped]
  simp_rw [mass_histogram_exact, multiplicity_polynomial r hr]
  rw [mass_polynomial, hn]
  norm_num

theorem weights_nonnegative (r : ℕ) (q p : ℝ) (hq : 0 ≤ q) (hp : 0 ≤ p)
    (w : List ℕ) : 0 ≤ weight r q p w := by
  unfold weight
  positivity

lemma channel_normalized (r x : ℝ) (hr : r ≠ 0) :
    conservation r x + (r-1) * substitution r x = 1 := by
  unfold conservation substitution
  field_simp [hr]
  <;> ring

theorem physical_channel (r x : ℝ) (hr : 2 ≤ r) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ substitution r x ∧ 0 ≤ conservation r x ∧
    conservation r x ≤ 1 ∧ conservation r x + (r-1)*substitution r x = 1 := by
  have hr0 : 0 < r := by linarith
  have hr1 : 0 ≤ r-1 := by linarith
  have hp : 0 ≤ substitution r x := div_nonneg (by linarith) (le_of_lt hr0)
  have hq : 0 ≤ conservation r x := by unfold conservation; positivity
  have hq1 : conservation r x ≤ 1 := by
    unfold conservation
    apply (div_le_one hr0).2
    have hprod := mul_nonneg hr1 (sub_nonneg.mpr hx1)
    nlinarith
  exact ⟨hp, hq, hq1, channel_normalized r x (ne_of_gt hr0)⟩

theorem physical_mass (r : ℕ) (hr : 2 ≤ r) (x : ℝ) :
    mass r (conservation r x) (substitution r x) = 1 := by
  apply normalized_mass r hr
  apply channel_normalized
  exact_mod_cast (by omega : r ≠ 0)

theorem single_leaf_formula (r x : ℝ) (hr : r ≠ 0) :
    singleLeaf r x = (1 + (r-1)*x^2)/r := by
  unfold singleLeaf conservation substitution
  field_simp [hr]
  <;> ring

/-- The finite literal-history certificate, followed by polynomial simplification. -/
theorem accuracy_formula (r : ℕ) (hr : 2 ≤ r) (x : ℝ) :
    accuracy r x - singleLeaf r x =
      ((r : ℝ)-1)*x^2*(1-x)*cubic r x / (3*(r : ℝ)^3) := by
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  unfold accuracy
  rw [accuracy_grouped]
  simp_rw [score_histogram_exact, multiplicity_polynomial r hr]
  norm_num [Fintype.sum_prod_type, Fin.sum_univ_succ, scoreTable, scoreRows,
    falling, conservation, substitution, singleLeaf, cubic]
  field_simp [hr0]
  <;> ring

theorem sign_criterion (r : ℕ) (hr : 2 ≤ r) (x : ℝ)
    (hx : 0 < x) (hx1 : x < 1) :
    accuracy r x < singleLeaf r x ↔ cubic r x < 0 := by
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : 0 < (r : ℝ) := by linarith
  have hr1 : 0 < (r : ℝ)-1 := by linarith
  have hxx : 0 < 1-x := by linarith
  have hc : 0 < (((r : ℝ)-1)*x^2*(1-x)) / (3*(r : ℝ)^3) := by positivity
  have he := accuracy_formula r hr x
  have hm : accuracy r x - singleLeaf r x =
      ((((r : ℝ)-1)*x^2*(1-x)) / (3*(r : ℝ)^3)) * cubic r x := by
    rw [he]
    ring
  rw [← sub_neg, hm]
  simpa only [mul_zero] using
    (mul_lt_mul_iff_right₀ hc :
      ((((r : ℝ)-1)*x^2*(1-x))/(3*(r : ℝ)^3))*cubic r x <
      ((((r : ℝ)-1)*x^2*(1-x))/(3*(r : ℝ)^3))*0 ↔ cubic r x < 0)

/-- A fixed interior, positive-length witness for every sufficiently large alphabet. -/
theorem fixed_signal_formula (r : ℕ) (hr : 2 ≤ r) :
    singleLeaf r (1/12) - accuracy r (1/12) = deficit r := by
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have he := accuracy_formula r hr (1/12)
  have hi : ((r : ℝ)-1)*(1/12 : ℝ)^2*(1-(1/12 : ℝ))*cubic r (1/12) /
      (3*(r : ℝ)^3) = -deficit r := by
    unfold cubic deficit
    field_simp [hr0]
    <;> ring
  rw [hi] at he
  linarith

theorem witness_123 :
    singleLeaf 123 (1/12) = 133/8856 ∧
    accuracy 123 (1/12) = 62585921305/4167389316096 ∧
    singleLeaf 123 (1/12) - accuracy 123 (1/12) = 210023/4167389316096 := by
  have hf := fixed_signal_formula 123 (by norm_num)
  have hl : singleLeaf 123 (1/12) = 133/8856 := by
    norm_num [singleLeaf, conservation, substitution]
  norm_num [deficit] at hf
  constructor
  · exact hl
  constructor <;> linarith

lemma cubic_122_left (x : ℝ) :
    cubic 122 x = 84240*(x-793/9360)^2 + 107/80 +
      28800*x^2*(1/10-x) := by unfold cubic; ring

lemma cubic_122_right (x : ℝ) :
    cubic 122 x = 21 + 2286*(x-1/10) +
      (78480-28800*(x-1/10))*(x-1/10)^2 := by unfold cubic; ring

lemma cubic_122_positive (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    0 < cubic 122 x := by
  by_cases hs : x ≤ 1/10
  · rw [cubic_122_left]
    have hdiff : 0 ≤ 1/10-x := by linarith
    have hlast : 0 ≤ 28800*x^2*(1/10-x) := by positivity
    nlinarith [sq_nonneg (x-793/9360)]
  · have hz : 0 ≤ x-1/10 := by linarith
    have hb : 0 ≤ 78480-28800*(x-1/10) := by linarith
    rw [cubic_122_right]
    have hp : 0 ≤ (78480-28800*(x-1/10))*(x-1/10)^2 := by positivity
    nlinarith

/-- The sharp positive range is one continuous two-parameter certificate. -/
theorem cubic_small_alphabet (r x : ℝ) (hr : 2 ≤ r) (hr122 : r ≤ 122)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) : 0 < cubic r x := by
  let t := r - 2
  let f := -2*x^3+6*x^2-x
  let g := 6*x^2+x+5
  let h := 6*x+6
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have ht120 : t ≤ 120 := by dsimp [t]; linarith
  have hg : 0 < g := by dsimp [g]; nlinarith [sq_nonneg x]
  have hh : 0 < h := by dsimp [h]; linarith
  have hid : cubic r x = t^2*f+t*g+h := by dsimp [t, f, g, h, cubic]; ring
  by_cases hf : 0 ≤ f
  · rw [hid]
    have htf : 0 ≤ t^2*f := by positivity
    have htg : 0 ≤ t*g := by positivity
    linarith
  · have h122 := cubic_122_positive x hx hx1
    have htwo : 0 < cubic 2 x := by unfold cubic; nlinarith
    have hinter : 120*cubic r x =
        (120-t)*cubic 2 x+t*cubic 122 x-120*t*(120-t)*f := by
      dsimp [t, f, cubic]
      ring
    have hrem : 0 ≤ -120*t*(120-t)*f := by
      have hn : 0 ≤ -f := by linarith
      have heq : -120*t*(120-t)*f = 120*t*(120-t)*(-f) := by ring
      rw [heq]
      have hleft : 0 ≤ 120-t := by linarith
      positivity
    have hleft : 0 ≤ 120-t := by linarith
    have hl : 0 ≤ (120-t)*cubic 2 x := by positivity
    have hr' : 0 ≤ t*cubic 122 x := by positivity
    by_cases ht0 : t = 0
    · have heq : r = 2 := by dsimp [t] at ht0; linarith
      simpa [heq] using htwo
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      have hp : 0 < t*cubic 122 x := mul_pos htpos h122
      nlinarith

theorem dominance_through_122 (r : ℕ) (hr : 2 ≤ r) (hu : r ≤ 122)
    (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    singleLeaf r x ≤ accuracy r x := by
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hru : (r : ℝ) ≤ 122 := by exact_mod_cast hu
  have hh := cubic_small_alphabet r x hr2 hru hx hx1
  have he := accuracy_formula r hr x
  have hr0 : 0 < (r : ℝ) := by linarith
  have hr1 : 0 ≤ (r : ℝ)-1 := by linarith
  have hxx : 0 ≤ 1-x := by linarith
  have hp : 0 ≤ ((r : ℝ)-1)*x^2*(1-x)*cubic r x / (3*(r : ℝ)^3) := by positivity
  linarith

theorem strict_dominance_through_122 (r : ℕ) (hr : 2 ≤ r) (hu : r ≤ 122)
    (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    singleLeaf r x < accuracy r x := by
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hru : (r : ℝ) ≤ 122 := by exact_mod_cast hu
  have hh := cubic_small_alphabet r x hr2 hru (le_of_lt hx) (le_of_lt hx1)
  have he := accuracy_formula r hr x
  have hr0 : 0 < (r : ℝ) := by linarith
  have hr1 : 0 < (r : ℝ)-1 := by linarith
  have hxx : 0 < 1-x := by linarith
  have hp : 0 < ((r : ℝ)-1)*x^2*(1-x)*cubic r x / (3*(r : ℝ)^3) := by positivity
  linarith

lemma witness_polynomial_positive (r : ℝ) (hr : 123 ≤ r) :
    0 < 37*r^2 - 4576*r + 3388 := by
  have hid : 37*r^2-4576*r+3388 =
      37*(r-123)^2+4526*(r-123)+313 := by ring
  rw [hid]
  nlinarith [sq_nonneg (r-123)]

theorem uniform_counterexamples (r : ℕ) (hr : 123 ≤ r) :
    accuracy r (1/12) < singleLeaf r (1/12) := by
  have hr2 : 2 ≤ r := by omega
  have hr123 : (123 : ℝ) ≤ r := by exact_mod_cast hr
  have hp := witness_polynomial_positive r hr123
  have hr0 : 0 < (r : ℝ) := by linarith
  have hr1 : 0 < (r : ℝ)-1 := by linarith
  have hd : 0 < deficit r := by unfold deficit; positivity
  have he := fixed_signal_formula r hr2
  linarith

theorem sharp_alphabet_cutoff (r : ℕ) (hr : 2 ≤ r) :
    (∃ x : ℝ, 0 < x ∧ x < 1 ∧ accuracy r x < singleLeaf r x) ↔ 123 ≤ r := by
  constructor
  · rintro ⟨x, hx, hx1, hbad⟩
    by_contra hn
    have hu : r ≤ 122 := by omega
    have hgood := dominance_through_122 r hr hu x (le_of_lt hx) (le_of_lt hx1)
    linarith
  · intro hlarge
    exact ⟨1/12, by norm_num, by norm_num, uniform_counterexamples r hlarge⟩

/-- A quantitative, nonzero large-alphabet deficit; no numerical limit is assumed. -/
theorem alphabet_limit_error (r : ℝ) (hr : 2 ≤ r) :
    0 < alphabetLimit - deficit r ∧
    alphabetLimit - deficit r ≤ 50743 / (4478976*r) := by
  have hr0 : 0 < r := by linarith
  have hn : r ≠ 0 := ne_of_gt hr0
  have hid : alphabetLimit - deficit r =
      11*(4613*r^2-7964*r+3388)/(4478976*r^3) := by
    unfold alphabetLimit deficit
    field_simp [hn]
    <;> ring
  rw [hid]
  have hp : 0 < 4613*r^2-7964*r+3388 := by
    have hi : 4613*r^2-7964*r+3388 =
        4613*(r-2)^2+10488*(r-2)+5912 := by ring
    rw [hi]
    nlinarith [sq_nonneg (r-2)]
  constructor
  · positivity
  · have hden : 0 < (4478976 : ℝ)*r^3 := by positivity
    apply (div_le_iff₀ hden).2
    have hs : (50743 / (4478976*r)) * (4478976*r^3) = 50743*r^2 := by
      field_simp [hn]
      <;> ring
    rw [hs]
    nlinarith

end EqualEdgeFitchChallenge
