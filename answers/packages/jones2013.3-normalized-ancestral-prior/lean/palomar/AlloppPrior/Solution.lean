import Mathlib

/-! Independent Palomar environment. -/
open scoped Classical

namespace AlloppPriorChallenge

-- BEGIN SHARED DEFINITIONS
/-! Definitions for the finite ancestral allopolyploid prior. -/
open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

/-- Types of backwards events. An index chooses an unordered active pair or one active lineage. -/
inductive Event where
  | diploid (index : ℕ)
  | tetraploid (index : ℕ)
  | hybrid (index : ℕ)
  deriving DecidableEq, Repr

/-- An index is in the lexicographic list of unordered pairs, or in the active T list. -/
def legal (d t : ℕ) : Event → Prop
  | .diploid i => i < d.choose 2
  | .tetraploid i => i < t.choose 2
  | .hybrid i => i < t

def nextD (d : ℕ) : Event → ℕ
  | .diploid _ => d - 1
  | .tetraploid _ => d
  | .hybrid _ => d + 2

def nextT (t : ℕ) : Event → ℕ
  | .diploid _ => t
  | .tetraploid _ => t - 1
  | .hybrid _ => t - 1

/-- Complete finite event histories, without waiting times. -/
inductive ValidHistory : ℕ → ℕ → List Event → Prop where
  | stop : ValidHistory 1 0 []
  | step {d t : ℕ} {e : Event} {es : List Event} :
      1 ≤ d → legal d t e →
      ValidHistory (nextD d e) (nextT t e) es → ValidHistory d t (e :: es)

def hybridCount (es : List Event) : ℕ :=
  (es.filter fun e => match e with | .hybrid _ => true | _ => false).length

def diploidCount (es : List Event) : ℕ :=
  (es.filter fun e => match e with | .diploid _ => true | _ => false).length

def tetraploidCount (es : List Event) : ℕ :=
  (es.filter fun e => match e with | .tetraploid _ => true | _ => false).length

/-- The three unscaled per-choice rates are a, 2, and theta. -/
def totalRate (a theta : ℝ) (d t : ℕ) : ℝ :=
  a * (d.choose 2 : ℝ) + 2 * (t.choose 2 : ℝ) + theta * t

def eventRate (a theta : ℝ) : Event → ℝ
  | .diploid _ => a
  | .tetraploid _ => 2
  | .hybrid _ => theta

noncomputable def stepPGF (a theta z : ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0, d, t => if d = 1 ∧ t = 0 then 1 else 0
  | k + 1, d, t =>
      if d = 1 ∧ t = 0 then 1 else
      (∑ _i ∈ Finset.range (d.choose 2),
         a / totalRate a theta d t * stepPGF a theta z k (d - 1) t) +
      (∑ _i ∈ Finset.range (t.choose 2),
         2 / totalRate a theta d t * stepPGF a theta z k d (t - 1)) +
      (∑ _i ∈ Finset.range t,
         theta / totalRate a theta d t * z * stepPGF a theta z k (d + 2) (t - 1))

/-- Hybrid count PGF, including the empty-T case. -/
noncomputable def countPGF (theta z : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => ((n : ℝ) + theta * z) / ((n : ℝ) + theta) * countPGF theta z n

/-- Explicit finite enumeration of indexed chronological histories. -/
def histories : ℕ → ℕ → ℕ → List (List Event)
  | 0, d, t => if d = 1 ∧ t = 0 then [[]] else []
  | k + 1, d, t => if d = 1 ∧ t = 0 then [[]] else
      ((List.range (d.choose 2)).flatMap (fun i =>
        (histories k (d - 1) t).map (fun es => Event.diploid i :: es)) ++
      (List.range (t.choose 2)).flatMap (fun i =>
        (histories k d (t - 1)).map (fun es => Event.tetraploid i :: es))) ++
      (List.range t).flatMap (fun i =>
        (histories k (d + 2) (t - 1)).map (fun es => Event.hybrid i :: es))

/-- Product of actual indexed jump weights, with one z per hybrid. -/
noncomputable def pathFactor (a theta z : ℝ) : ℕ → ℕ → List Event → ℝ
  | _, _, [] => 1
  | d, t, e :: es =>
      (eventRate a theta e / totalRate a theta d t) *
      (match e with | .hybrid _ => z | _ => 1) *
      pathFactor a theta z (nextD d e) (nextT t e) es

noncomputable def pathCountWeight (a theta : ℝ) (d t h : ℕ) (es : List Event) : ℝ :=
  if hybridCount es = h then pathFactor a theta 1 d t es else 0

/-- Every event gets its actual state-dependent exponential clock. -/
def pathClocks (scale a theta : ℝ) : ℕ → ℕ → List Event → List ℝ
  | _, _, [] => []
  | d, t, e :: es => scale * totalRate a theta d t ::
      pathClocks scale a theta (nextD d e) (nextT t e) es

/-- The displayed continuous density on one indexed history and its gap coordinates. -/
noncomputable def pathDensity (scale a theta : ℝ) : ℕ → ℕ → List Event → List ℝ → ℝ
  | _, _, [], [] => 1
  | d, t, e :: es, x :: xs =>
      scale * eventRate a theta e * Real.exp (-(scale * totalRate a theta d t * x)) *
        pathDensity scale a theta (nextD d e) (nextT t e) es xs
  | _, _, _, _ => 0

/-- Exact count law, a triangular recurrence using O(t^2) arithmetic. -/
noncomputable def countMass (theta : ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, h + 1 =>
      ((n : ℝ) * countMass theta n (h + 1) + theta * countMass theta n h) /
        ((n : ℝ) + theta)

def rising (theta : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => ((n : ℝ) + theta) * rising theta n

/-- Count-specific sum over every finite indexed history (zero if more events than fuel). -/
noncomputable def stepMass (a theta : ℝ) : ℕ → ℕ → ℕ → ℕ → ℝ
  | 0, d, t, h => if d = 1 ∧ t = 0 ∧ h = 0 then 1 else 0
  | k + 1, d, t, h =>
      if d = 1 ∧ t = 0 then (if h = 0 then 1 else 0) else
      (∑ _i ∈ Finset.range (d.choose 2),
         a / totalRate a theta d t * stepMass a theta k (d - 1) t h) +
      (∑ _i ∈ Finset.range (t.choose 2),
         2 / totalRate a theta d t * stepMass a theta k d (t - 1) h) +
      (∑ _i ∈ Finset.range t,
         theta / totalRate a theta d t *
           if h = 0 then 0 else stepMass a theta k (d + 2) (t - 1) (h - 1))

/-- Integrated product of the actual exponential waiting densities. -/
noncomputable def clockIntegral : List ℝ → ℝ≥0∞
  | [] => 1
  | q :: qs => ∫⁻ x : ℝ, exponentialPDF q x * clockIntegral qs

/-- Conditional jump probability times the normalized waiting density. -/
noncomputable def eventDensity (q c x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (c / q) * exponentialPDF q x

def orientPair {A : Type*} (p : A × A) (b : Bool) : A × A :=
  if b then (p.2, p.1) else p

/-- Every asymmetric donor-parent pair has one independently observable orientation bit. -/
abbrev OrientationIndex {I : Type*} (p : I → ℕ × ℕ) := {i : I // (p i).1 ≠ (p i).2}

noncomputable def markingVector {I : Type*} (p : I → ℕ × ℕ)
    (b : OrientationIndex p → Bool) (i : I) : ℕ × ℕ :=
  if hi : (p i).1 ≠ (p i).2 then orientPair (p i) (b ⟨i, hi⟩) else p i

/-- Reassign desired hybrid-count mass while retaining the conditional network law. -/
noncomputable def retarget {A B : Type*} (w : A → ℝ) (key : A → B) (old target : B → ℝ) (x : A) : ℝ :=
  w x * target (key x) / old (key x)

noncomputable def fibreMass {A B : Type*} [Fintype A] [DecidableEq B]
    (w : A → ℝ) (key : A → B) (b : B) : ℝ := ∑ a, if key a = b then w a else 0
-- END SHARED DEFINITIONS

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

private lemma choose_zero_of_not_two (n : ℕ) (hn : ¬ 2 ≤ n) : n.choose 2 = 0 :=
  Nat.choose_eq_zero_of_lt (by omega)

private lemma legal_diploid {d i : ℕ} (hi : i < d.choose 2) : 2 ≤ d := by
  by_contra h
  rw [choose_zero_of_not_two d h] at hi
  omega

/-- Every actual event strictly decreases the finite potential. -/
theorem potential_decreases {d t : ℕ} {e : Event} (hd : 1 ≤ d) (he : legal d t e) :
    nextD d e + 3 * nextT t e < d + 3 * t := by
  cases e with
  | diploid i =>
      have h := legal_diploid he
      simp only [nextD, nextT]
      omega
  | tetraploid i =>
      have h := legal_diploid he
      simp only [nextD, nextT]
      omega
  | hybrid i =>
      simp only [legal] at he
      simp only [nextD, nextT]
      omega

/-- The three event counts determine the dimension and bound every history. -/
theorem history_counts {d t : ℕ} {es : List Event} (h : ValidHistory d t es) :
    diploidCount es + 1 = d + 2 * hybridCount es ∧
    tetraploidCount es + hybridCount es = t ∧
    es.length = diploidCount es + tetraploidCount es + hybridCount es := by
  induction h with
  | stop => simp [diploidCount, tetraploidCount, hybridCount]
  | @step d t e es hd he h ih =>
      cases e with
      | diploid i =>
          have hi : 2 ≤ d := legal_diploid he
          simp only [nextD, nextT] at ih
          simp only [diploidCount, tetraploidCount, hybridCount, List.filter_cons,
            List.length_cons, Bool.false_eq_true, if_false, if_true] at *
          omega
      | tetraploid i =>
          have hi : 2 ≤ t := legal_diploid he
          simp only [nextD, nextT] at ih
          simp only [diploidCount, tetraploidCount, hybridCount, List.filter_cons,
            List.length_cons, Bool.false_eq_true, if_false, if_true] at *
          omega
      | hybrid i =>
          have hi : 0 < t := by simpa [legal] using (lt_of_le_of_lt (Nat.zero_le i) he)
          simp only [nextD, nextT] at ih
          simp only [diploidCount, tetraploidCount, hybridCount, List.filter_cons,
            List.length_cons, Bool.false_eq_true, if_false, if_true] at *
          omega

theorem history_dimension {d t : ℕ} {es : List Event} (h : ValidHistory d t es) :
    es.length + 1 = d + t + 2 * hybridCount es ∧ es.length + 1 ≤ d + 3 * t := by
  obtain ⟨hD, hT, hL⟩ := history_counts h
  omega

theorem totalRate_pos {a theta : ℝ} (ha : 0 < a) (htheta : 0 < theta)
    {d t : ℕ} (hd : 1 ≤ d) (hstop : ¬ (d = 1 ∧ t = 0)) :
    0 < totalRate a theta d t := by
  have hnD : 0 ≤ (d.choose 2 : ℝ) := Nat.cast_nonneg _
  have hnT : 0 ≤ (t.choose 2 : ℝ) := Nat.cast_nonneg _
  have hnt : 0 ≤ (t : ℝ) := Nat.cast_nonneg _
  unfold totalRate
  by_cases ht : t = 0
  · subst t
    have hd2 : 2 ≤ d := by omega
    have hp : 0 < (d.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hd2
    simpa using mul_pos ha hp
  · have hp : 0 < (t : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ht
    nlinarith [mul_nonneg ha.le hnD, mul_pos htheta hp]

/-- All indexed choices at an active state have exactly total mass one. -/
theorem outgoing_mass {a theta : ℝ} (ha : 0 < a) (htheta : 0 < theta)
    {d t : ℕ} (hd : 1 ≤ d) (hstop : ¬ (d = 1 ∧ t = 0)) :
    (∑ _i ∈ Finset.range (d.choose 2), a / totalRate a theta d t) +
    (∑ _i ∈ Finset.range (t.choose 2), 2 / totalRate a theta d t) +
    (∑ _i ∈ Finset.range t, theta / totalRate a theta d t) = 1 := by
  have hq := (totalRate_pos ha htheta hd hstop).ne'
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp
  unfold totalRate
  ring

/-- Actual continuous waiting densities integrate to one in every dimension. -/
theorem clock_normalized (qs : List ℝ) (hqs : ∀ q ∈ qs, 0 < q) : clockIntegral qs = 1 := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
      have hq : 0 < q := hqs q (by simp)
      have htail : ∀ r ∈ qs, 0 < r := by intro r hr; exact hqs r (by simp [hr])
      simp only [clockIntegral, ih htail, mul_one]
      exact lintegral_exponentialPDF_eq_one hq

/-- Integrating the true rate-times-survival event density gives its jump weight. -/
theorem event_density_integral {q c : ℝ} (hq : 0 < q) :
    (∫⁻ x : ℝ, eventDensity q c x) = ENNReal.ofReal (c / q) := by
  unfold eventDensity
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_exponentialPDF_eq_one hq, mul_one]

/-- The density really is c exp(-q x) on nonnegative gaps. -/
theorem event_density_formula {q c x : ℝ} (hq : 0 < q) (hc : 0 ≤ c) (hx : 0 ≤ x) :
    eventDensity q c x = ENNReal.ofReal (c * Real.exp (-(q * x))) := by
  rw [eventDensity, exponentialPDF_of_nonneg hx,
    ← ENNReal.ofReal_mul (div_nonneg hc hq.le)]
  congr 1
  field_simp


/-- The full continuous density is strictly positive in every matching gap dimension. -/
theorem path_density_positive {scale a theta : ℝ}
    (hs : 0 < scale) (ha : 0 < a) (htheta : 0 < theta)
    (d t : ℕ) (es : List Event) (xs : List ℝ) (hlen : es.length = xs.length) :
    0 < pathDensity scale a theta d t es xs := by
  induction es generalizing d t xs with
  | nil =>
      cases xs <;> simp [pathDensity] at hlen ⊢
  | cons e es ih =>
      cases xs with
      | nil => simp at hlen
      | cons x xs =>
          have hc : 0 < eventRate a theta e := by cases e <;> simp [eventRate, ha, htheta]
          simp only [pathDensity]
          exact mul_pos (mul_pos (mul_pos hs hc) (Real.exp_pos _))
            (ih (nextD d e) (nextT t e) xs (by simpa using hlen))

open scoped BigOperators

private lemma choose_zero_count (n : ℕ) (hn : ¬ 2 ≤ n) : n.choose 2 = 0 :=
  Nat.choose_eq_zero_of_lt (by omega)

/-- Exact generating function after enough steps to include every history. -/
theorem all_histories_pgf {a theta : ℝ} (ha : 0 < a) (htheta : 0 < theta)
    (z : ℝ) (fuel d t : ℕ) (hd : 1 ≤ d) (hf : d + 3 * t ≤ fuel + 1) :
    stepPGF a theta z fuel d t = countPGF theta z t := by
  induction fuel generalizing d t with
  | zero =>
      have hD : d = 1 := by omega
      have hT : t = 0 := by omega
      subst d; subst t
      simp [stepPGF, countPGF]
  | succ fuel ih =>
      by_cases hs : d = 1 ∧ t = 0
      · rcases hs with ⟨rfl, rfl⟩
        simp [stepPGF, countPGF]
      have hq := (totalRate_pos ha htheta hd hs).ne'
      have hD : (d.choose 2 : ℝ) *
          (a / totalRate a theta d t * stepPGF a theta z fuel (d - 1) t) =
          (d.choose 2 : ℝ) * (a / totalRate a theta d t * countPGF theta z t) := by
        by_cases h2 : 2 ≤ d
        · rw [ih (d - 1) t (by omega) (by omega)]
        · simp [choose_zero_count d h2]
      have hT : (t.choose 2 : ℝ) *
          (2 / totalRate a theta d t * stepPGF a theta z fuel d (t - 1)) =
          (t.choose 2 : ℝ) * (2 / totalRate a theta d t * countPGF theta z (t - 1)) := by
        by_cases h2 : 2 ≤ t
        · rw [ih d (t - 1) hd (by omega)]
        · simp [choose_zero_count t h2]
      have hH : (t : ℝ) *
          (theta / totalRate a theta d t * z * stepPGF a theta z fuel (d + 2) (t - 1)) =
          (t : ℝ) * (theta / totalRate a theta d t * z * countPGF theta z (t - 1)) := by
        by_cases ht : t = 0
        · simp [ht]
        · rw [ih (d + 2) (t - 1) (by omega) (by omega)]
      simp only [stepPGF, if_neg hs, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hD, hT, hH]
      cases t with
      | zero =>
          simp only [Nat.choose_zero_succ, Nat.cast_zero, mul_zero, zero_mul,
            add_zero, countPGF, mul_one]
          have heq : totalRate a theta d 0 = a * (d.choose 2 : ℝ) := by
            simp [totalRate]
          rw [heq] at hq ⊢
          have hchoose := (mul_ne_zero_iff.mp hq).2
          field_simp [hchoose, ha.ne']
      | succ n =>
          have hn : (n : ℝ) + theta ≠ 0 := by positivity
          simp only [Nat.succ_sub_one, countPGF]
          generalize hrate : totalRate a theta d (n + 1) = q at hq ⊢
          field_simp [hq, hn]
          rw [← hrate]
          simp only [totalRate, Nat.cast_choose_two, Nat.cast_add, Nat.cast_one]
          ring

/-- The prior over all indexed histories is normalized, with no dimension-dependent unknown. -/
theorem history_normalized {a theta : ℝ} (ha : 0 < a) (htheta : 0 < theta)
    (fuel d t : ℕ) (hd : 1 ≤ d) (hf : d + 3 * t ≤ fuel + 1) :
    stepPGF a theta 1 fuel d t = 1 := by
  rw [all_histories_pgf ha htheta 1 fuel d t hd hf]
  clear hf
  induction t with
  | zero => rfl
  | succ n ih =>
      have hn : (n : ℝ) + theta ≠ 0 := by positivity
      simp [countPGF, ih, hn]

/-- The independent-Bernoulli factorization is exact, including t = 0. -/
theorem hybrid_pgf_product (theta z : ℝ) (t : ℕ) :
    countPGF theta z t = ∏ i ∈ Finset.range t, ((i : ℝ) + theta * z) / ((i : ℝ) + theta) := by
  induction t with
  | zero => simp [countPGF]
  | succ n ih =>
      rw [countPGF, Finset.prod_range_succ, ih]
      ring

/-- The exact normalizing polynomial is positive for every allowed count. -/
theorem rising_pos {theta : ℝ} (htheta : 0 < theta) (n : ℕ) : 0 < rising theta n := by
  induction n with
  | zero => norm_num [rising]
  | succ n ih =>
      exact mul_pos (by positivity) ih

/-- Classical Ewens coefficients, here obtained as the origin-count law. -/
theorem countMass_stirling {theta : ℝ} (htheta : 0 < theta) (n h : ℕ) :
    countMass theta n h = (Nat.stirlingFirst n h : ℝ) * theta ^ h / rising theta n := by
  induction n generalizing h with
  | zero => cases h <;> simp [countMass, rising]
  | succ n ih =>
      have hn : (n : ℝ) + theta ≠ 0 := by positivity
      have hr : rising theta n ≠ 0 := (rising_pos htheta n).ne'
      cases h with
      | zero => simp [countMass, Nat.stirlingFirst_succ_zero]
      | succ h =>
          rw [countMass, ih, ih, Nat.stirlingFirst_succ_succ, rising]
          push_cast
          rw [pow_succ]
          field_simp [hn, hr]
          <;> ring

/-- The exact origin-count coefficients are independent of the diploid rate and count. -/
theorem all_histories_count {a theta : ℝ} (ha : 0 < a) (htheta : 0 < theta)
    (fuel d t h : ℕ) (hd : 1 ≤ d) (hf : d + 3 * t ≤ fuel + 1) :
    stepMass a theta fuel d t h = countMass theta t h := by
  induction fuel generalizing d t h with
  | zero =>
      have hD : d = 1 := by omega
      have hT : t = 0 := by omega
      subst d; subst t
      cases h <;> simp [stepMass, countMass]
  | succ fuel ih =>
      by_cases hs : d = 1 ∧ t = 0
      · rcases hs with ⟨rfl, rfl⟩
        cases h <;> simp [stepMass, countMass]
      have hq := (totalRate_pos ha htheta hd hs).ne'
      have hD : (d.choose 2 : ℝ) *
          (a / totalRate a theta d t * stepMass a theta fuel (d - 1) t h) =
          (d.choose 2 : ℝ) * (a / totalRate a theta d t * countMass theta t h) := by
        by_cases h2 : 2 ≤ d
        · rw [ih (d - 1) t h (by omega) (by omega)]
        · simp [choose_zero_count d h2]
      have hT : (t.choose 2 : ℝ) *
          (2 / totalRate a theta d t * stepMass a theta fuel d (t - 1) h) =
          (t.choose 2 : ℝ) * (2 / totalRate a theta d t * countMass theta (t - 1) h) := by
        by_cases h2 : 2 ≤ t
        · rw [ih d (t - 1) h hd (by omega)]
        · simp [choose_zero_count t h2]
      have hH : (t : ℝ) *
          (theta / totalRate a theta d t *
            if h = 0 then 0 else stepMass a theta fuel (d + 2) (t - 1) (h - 1)) =
          (t : ℝ) * (theta / totalRate a theta d t *
            if h = 0 then 0 else countMass theta (t - 1) (h - 1)) := by
        by_cases ht : t = 0
        · simp [ht]
        · by_cases hh : h = 0
          · simp [hh]
          · rw [ih (d + 2) (t - 1) (h - 1) (by omega) (by omega)]
      simp only [stepMass, if_neg hs, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hD, hT, hH]
      cases t with
      | zero =>
          simp only [Nat.choose_zero_succ, Nat.cast_zero, mul_zero, zero_mul, add_zero]
          have heq : totalRate a theta d 0 = a * (d.choose 2 : ℝ) := by simp [totalRate]
          rw [heq] at hq ⊢
          have hchoose := (mul_ne_zero_iff.mp hq).2
          field_simp [hchoose, ha.ne']
          <;> ring
      | succ n =>
          have hn : (n : ℝ) + theta ≠ 0 := by positivity
          cases h with
          | zero =>
              cases n <;> simp [countMass]
          | succ h =>
              simp only [Nat.succ_ne_zero, if_false, Nat.succ_sub_one, countMass]
              generalize hrate : totalRate a theta d (n + 1) = q at hq ⊢
              field_simp [hq, hn]
              rw [← hrate]
              simp only [totalRate, Nat.cast_choose_two, Nat.cast_add, Nat.cast_one]
              ring

theorem countMass_nonneg {theta : ℝ} (htheta : 0 < theta) (n h : ℕ) :
    0 ≤ countMass theta n h := by
  induction n generalizing h with
  | zero => cases h <;> simp [countMass]
  | succ n ih =>
      cases h with
      | zero => simp [countMass]
      | succ h =>
          simp only [countMass]
          exact div_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg n) (ih (h + 1)))
            (mul_nonneg htheta.le (ih h))) (by positivity)

/-- Every possible nonempty origin count has positive mass, permitting exact retargeting. -/
theorem countMass_pos {theta : ℝ} (htheta : 0 < theta) (n h : ℕ)
    (hh : 1 ≤ h) (hhn : h ≤ n) : 0 < countMass theta n h := by
  induction n generalizing h with
  | zero => omega
  | succ n ih =>
      cases h with
      | zero => omega
      | succ h =>
          have hn : 0 < (n : ℝ) + theta := by positivity
          rw [countMass]
          apply div_pos _ hn
          by_cases hz : h = 0
          · subst h
            by_cases hn0 : n = 0
            · subst n
              simpa [countMass] using htheta
            · have hnp : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
              have hp := ih 1 (by omega) (by omega)
              exact add_pos_of_pos_of_nonneg (mul_pos hnp hp)
                (mul_nonneg htheta.le (countMass_nonneg htheta n 0))
          · have hp := ih h (by omega) (by omega)
            exact add_pos_of_nonneg_of_pos
              (mul_nonneg (Nat.cast_nonneg n) (countMass_nonneg htheta n (h + 1)))
              (mul_pos htheta hp)


/-- No more origins than sampled tetraploids can occur. -/
theorem countMass_eq_zero_of_gt {theta : ℝ} (htheta : 0 < theta) (n h : ℕ)
    (hh : n < h) : countMass theta n h = 0 := by
  rw [countMass_stirling htheta, Nat.stirlingFirst_eq_zero_of_lt hh]
  simp

/-- The no-tetraploid boundary has exactly zero origins. -/
theorem countMass_empty (theta : ℝ) : countMass theta 0 0 = 1 := rfl

/-- The displayed formula is exactly the integrated mass of all histories with H = h. -/
theorem exact_hybrid_count {a theta : ℝ} (ha : 0 < a) (htheta : 0 < theta)
    (fuel d t h : ℕ) (hd : 1 ≤ d) (hf : d + 3 * t ≤ fuel + 1) :
    stepMass a theta fuel d t h =
      (Nat.stirlingFirst t h : ℝ) * theta ^ h / rising theta t := by
  rw [all_histories_count ha htheta fuel d t h hd hf, countMass_stirling htheta]

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

private theorem sum_range_list (f : ℕ → ℝ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

private theorem sum_flatMap_map {A B : Type*} (xs : List A) (g : A → List B) (f : B → ℝ) :
    ((xs.flatMap g).map f).sum = (xs.map fun x => ((g x).map f).sum).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

private theorem sum_mul_map {A : Type*} (xs : List A) (f : A → ℝ) (c : ℝ) :
    (xs.map fun x => c * f x).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, mul_add]

private theorem branch_sum (n : ℕ) (tag : ℕ → Event) (ps : List (List Event))
    (f : List Event → ℝ) :
    (((List.range n).flatMap fun i => ps.map fun es => tag i :: es).map f).sum =
      ∑ i ∈ Finset.range n, (ps.map fun es => f (tag i :: es)).sum := by
  rw [sum_flatMap_map]
  simp only [List.map_map, Function.comp_def]
  exact sum_range_list _ _

/-- The recurrence sums concrete complete indexed histories, not a postulated count law. -/
theorem history_sum_eq_stepPGF (a theta z : ℝ) (fuel d t : ℕ) :
    ((histories fuel d t).map (pathFactor a theta z d t)).sum = stepPGF a theta z fuel d t := by
  induction fuel generalizing d t with
  | zero =>
      by_cases hs : d = 1 ∧ t = 0 <;> simp [histories, stepPGF, hs, pathFactor]
  | succ fuel ih =>
      by_cases hs : d = 1 ∧ t = 0
      · simp [histories, stepPGF, hs, pathFactor]
      · simp only [histories, stepPGF, if_neg hs, List.map_append, List.sum_append]
        rw [branch_sum, branch_sum, branch_sum]
        simp only [pathFactor, eventRate, nextD, nextT, mul_one, sum_mul_map, ih]

private theorem countWeight_dip (a theta : ℝ) (d t h i : ℕ) (es : List Event) :
    pathCountWeight a theta d t h (.diploid i :: es) =
      a / totalRate a theta d t * pathCountWeight a theta (d - 1) t h es := by
  simp only [pathCountWeight, hybridCount, List.filter_cons, Bool.false_eq_true,
    if_false, pathFactor, eventRate, nextD, nextT, mul_one]
  split_ifs <;> simp_all

private theorem countWeight_tetra (a theta : ℝ) (d t h i : ℕ) (es : List Event) :
    pathCountWeight a theta d t h (.tetraploid i :: es) =
      2 / totalRate a theta d t * pathCountWeight a theta d (t - 1) h es := by
  simp only [pathCountWeight, hybridCount, List.filter_cons, Bool.false_eq_true,
    if_false, pathFactor, eventRate, nextD, nextT, mul_one]
  split_ifs <;> simp_all

private theorem countWeight_hybrid_zero (a theta : ℝ) (d t i : ℕ) (es : List Event) :
    pathCountWeight a theta d t 0 (.hybrid i :: es) = 0 := by
  simp [pathCountWeight, hybridCount]

private theorem countWeight_hybrid_succ (a theta : ℝ) (d t h i : ℕ) (es : List Event) :
    pathCountWeight a theta d t (h + 1) (.hybrid i :: es) =
      theta / totalRate a theta d t * pathCountWeight a theta (d + 2) (t - 1) h es := by
  simp only [pathCountWeight, hybridCount, List.filter_cons, if_true, List.length_cons,
    Nat.add_right_cancel_iff, pathFactor, eventRate, nextD, nextT, mul_one]
  split_ifs <;> simp_all

/-- Count-specific masses sum the concrete history probabilities in each count fibre. -/
theorem history_sum_eq_stepMass (a theta : ℝ) (fuel d t h : ℕ) :
    ((histories fuel d t).map (pathCountWeight a theta d t h)).sum =
      stepMass a theta fuel d t h := by
  induction fuel generalizing d t h with
  | zero =>
      by_cases hs : d = 1 ∧ t = 0
      · rcases hs with ⟨rfl, rfl⟩
        cases h <;> simp [histories, stepMass, pathCountWeight, pathFactor, hybridCount]
      · simp [histories, stepMass, hs, show ¬ (d = 1 ∧ t = 0 ∧ h = 0) from fun h => hs ⟨h.1, h.2.1⟩]
  | succ fuel ih =>
      by_cases hs : d = 1 ∧ t = 0
      · rcases hs with ⟨rfl, rfl⟩
        cases h <;> simp [histories, stepMass, pathCountWeight, pathFactor, hybridCount]
      · simp only [histories, stepMass, if_neg hs, List.map_append, List.sum_append]
        rw [branch_sum, branch_sum, branch_sum]
        cases h with
        | zero =>
            simp [countWeight_dip, countWeight_tetra, countWeight_hybrid_zero,
              sum_mul_map, ih]
        | succ h =>
            simp only [countWeight_dip, countWeight_tetra, countWeight_hybrid_succ,
              Nat.succ_ne_zero, if_false, Nat.succ_sub_one, sum_mul_map, ih]

private theorem legal_nonterminal {d t : ℕ} {e : Event} (he : legal d t e) :
    ¬ (d = 1 ∧ t = 0) := by
  rintro ⟨rfl, rfl⟩
  cases e <;> simp [legal] at he

private theorem legal_nextD_positive {d t : ℕ} {e : Event}
    (hd : 1 ≤ d) (he : legal d t e) : 1 ≤ nextD d e := by
  cases e with
  | diploid i =>
      have h2 : 2 ≤ d := by
        by_contra h
        have hz : d.choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [legal, hz] at he
      simp [nextD]
      omega
  | tetraploid i => simpa [nextD] using hd
  | hybrid i => simp [nextD]

private theorem branches_nodup (n : ℕ) (tag : ℕ → Event)
    (htag : Function.Injective tag) (ps : List (List Event)) (hp : ps.Nodup) :
    ((List.range n).flatMap fun i => ps.map fun es => tag i :: es).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨?_, ?_⟩
  · intro i hi
    exact hp.map (fun _ _ h => (List.cons.inj h).2)
  · exact (List.nodup_range : (List.range n).Nodup).imp fun {i j} hij es hi hj => by
      rcases List.mem_map.mp hi with ⟨x, hx, hxe⟩
      rcases List.mem_map.mp hj with ⟨y, hy, hye⟩
      exact hij (htag (List.cons.inj (hxe.trans hye.symm)).1)

private theorem branches_disjoint (n m : ℕ) (tag tag' : ℕ → Event)
    (hdiff : ∀ i j, tag i ≠ tag' j) (ps qs : List (List Event)) :
    List.Disjoint ((List.range n).flatMap fun i => ps.map fun es => tag i :: es)
      ((List.range m).flatMap fun i => qs.map fun es => tag' i :: es) := by
  intro es he hf
  simp only [List.mem_flatMap, List.mem_map] at he hf
  rcases he with ⟨i, hi, x, hx, hxe⟩
  rcases hf with ⟨j, hj, y, hy, hye⟩
  exact hdiff i j (List.cons.inj (hxe.trans hye.symm)).1

/-- Histories are enumerated without multiplicities. -/
theorem histories_nodup (fuel d t : ℕ) : (histories fuel d t).Nodup := by
  induction fuel generalizing d t with
  | zero =>
      by_cases hs : d = 1 ∧ t = 0 <;> simp [histories, hs]
  | succ fuel ih =>
      by_cases hs : d = 1 ∧ t = 0
      · simp [histories, hs]
      · simp only [histories, if_neg hs]
        have hd := branches_nodup (d.choose 2) Event.diploid
          (by intro i j h; cases h; rfl) _ (ih (d - 1) t)
        have ht := branches_nodup (t.choose 2) Event.tetraploid
          (by intro i j h; cases h; rfl) _ (ih d (t - 1))
        have hh := branches_nodup t Event.hybrid
          (by intro i j h; cases h; rfl) _ (ih (d + 2) (t - 1))
        refine List.Nodup.append (List.Nodup.append hd ht ?_) hh ?_
        · exact branches_disjoint _ _ Event.diploid Event.tetraploid (by intro i j h; cases h) _ _
        · intro es he hf
          rcases List.mem_append.mp he with he | he
          · exact branches_disjoint _ _ Event.diploid Event.hybrid
              (by intro i j h; cases h) _ _ he hf
          · exact branches_disjoint _ _ Event.tetraploid Event.hybrid
              (by intro i j h; cases h) _ _ he hf

/-- Every enumerated object is a genuine terminating legal event history. -/
theorem enumerated_valid (fuel d t : ℕ) (hd : 1 ≤ d) (es : List Event)
    (he : es ∈ histories fuel d t) : ValidHistory d t es := by
  induction fuel generalizing d t es with
  | zero =>
      by_cases hs : d = 1 ∧ t = 0
      · rcases hs with ⟨rfl, rfl⟩
        have hes : es = [] := by simpa [histories] using he
        subst es
        exact .stop
      · simp [histories, hs] at he
  | succ fuel ih =>
      by_cases hs : d = 1 ∧ t = 0
      · rcases hs with ⟨rfl, rfl⟩
        have hes : es = [] := by simpa [histories] using he
        subst es
        exact .stop
      · simp only [histories, if_neg hs, List.mem_append, List.mem_flatMap,
          List.mem_map, List.mem_range] at he
        rcases he with (⟨i, hi, tail, htail, rfl⟩ | ⟨i, hi, tail, htail, rfl⟩) |
          ⟨i, hi, tail, htail, rfl⟩
        · exact .step hd hi (ih (d - 1) t
            (legal_nextD_positive (t := t) hd (e := .diploid i) hi) tail htail)
        · exact .step hd hi (ih d (t - 1) hd tail htail)
        · exact .step hd hi (ih (d + 2) (t - 1) (by omega) tail htail)

/-- Every legal complete history appears once its finite length fits in the budget. -/
theorem valid_enumerated {d t : ℕ} {es : List Event} (he : ValidHistory d t es)
    (fuel : ℕ) (hlen : es.length ≤ fuel) : es ∈ histories fuel d t := by
  induction he generalizing fuel with
  | stop => cases fuel <;> simp [histories]
  | @step d t e es hd hlegal htail ih =>
      cases fuel with
      | zero => simp at hlen
      | succ fuel =>
          have hs := legal_nonterminal hlegal
          have hp := ih fuel (by simpa using Nat.le_of_succ_le_succ hlen)
          cases e with
          | diploid i =>
              simp only [histories, if_neg hs, List.mem_append, List.mem_flatMap,
                List.mem_map, List.mem_range]
              exact Or.inl (Or.inl ⟨i, hlegal, es, hp, rfl⟩)
          | tetraploid i =>
              simp only [histories, if_neg hs, List.mem_append, List.mem_flatMap,
                List.mem_map, List.mem_range]
              exact Or.inl (Or.inr ⟨i, hlegal, es, hp, rfl⟩)
          | hybrid i =>
              simp only [histories, if_neg hs, List.mem_append, List.mem_flatMap,
                List.mem_map, List.mem_range]
              exact Or.inr ⟨i, hlegal, es, hp, rfl⟩

/-- All concrete history clocks have positive finite rates. -/
theorem history_clocks_positive {d t : ℕ} {es : List Event} (he : ValidHistory d t es)
    {scale a theta : ℝ} (hs : 0 < scale) (ha : 0 < a) (htheta : 0 < theta) :
    ∀ q ∈ pathClocks scale a theta d t es, 0 < q := by
  induction he with
  | stop => simp [pathClocks]
  | @step d t e es hd hlegal htail ih =>
      intro q hq
      simp only [pathClocks, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact mul_pos hs (totalRate_pos ha htheta hd (legal_nonterminal hlegal))
      · exact ih q hq

/-- Positive rate choices give every legal indexed history positive prior density. -/
theorem history_weight_positive {d t : ℕ} {es : List Event} (he : ValidHistory d t es)
    {a theta : ℝ} (ha : 0 < a) (htheta : 0 < theta) :
    0 < pathFactor a theta 1 d t es := by
  induction he with
  | stop => simp [pathFactor]
  | @step d t e es hd hlegal htail ih =>
      have hq := totalRate_pos ha htheta hd (legal_nonterminal hlegal)
      have hc : 0 < eventRate a theta e := by cases e <;> simp [eventRate, ha, htheta]
      cases e <;> simp only [pathFactor, eventRate, nextD, nextT, mul_one] at *
      all_goals positivity

/-- Full sum of integrated continuous densities across the changing history dimensions. -/
theorem continuous_history_normalized {scale a theta : ℝ}
    (hs : 0 < scale) (ha : 0 < a) (htheta : 0 < theta)
    (fuel d t : ℕ) (hd : 1 ≤ d) (hf : d + 3 * t ≤ fuel + 1) :
    ((histories fuel d t).map fun es => pathFactor a theta 1 d t es *
      (clockIntegral (pathClocks scale a theta d t es)).toReal).sum = 1 := by
  have heq : ((histories fuel d t).map fun es => pathFactor a theta 1 d t es *
      (clockIntegral (pathClocks scale a theta d t es)).toReal) =
      (histories fuel d t).map (pathFactor a theta 1 d t) := by
    apply List.map_congr_left
    intro es hes
    have hv := enumerated_valid fuel d t hd es hes
    rw [clock_normalized _ (history_clocks_positive hv hs ha htheta)]
    simp
  rw [heq, history_sum_eq_stepPGF]
  exact history_normalized ha htheta fuel d t hd hf


/-- Integrated continuous mass in one concrete origin-count fibre. -/
theorem continuous_count_mass {scale a theta : ℝ}
    (hs : 0 < scale) (ha : 0 < a) (htheta : 0 < theta)
    (fuel d t h : ℕ) (hd : 1 ≤ d) (hf : d + 3 * t ≤ fuel + 1) :
    ((histories fuel d t).map fun es => pathCountWeight a theta d t h es *
      (clockIntegral (pathClocks scale a theta d t es)).toReal).sum =
      countMass theta t h := by
  have heq : ((histories fuel d t).map fun es => pathCountWeight a theta d t h es *
      (clockIntegral (pathClocks scale a theta d t es)).toReal) =
      (histories fuel d t).map (pathCountWeight a theta d t h) := by
    apply List.map_congr_left
    intro es hes
    have hv := enumerated_valid fuel d t hd es hes
    rw [clock_normalized _ (history_clocks_positive hv hs ha htheta)]
    simp
  rw [heq, history_sum_eq_stepMass]
  exact all_histories_count ha htheta fuel d t h hd hf

/-- The count recalibration is executable on the actual finite history enumeration. -/
theorem retarget_history_class {a theta : ℝ} (ha : 0 < a) (htheta : 0 < theta)
    (fuel d t h : ℕ) (hd : 1 ≤ d) (hf : d + 3 * t ≤ fuel + 1)
    (target : ℝ) (hp : countMass theta t h ≠ 0) :
    ((histories fuel d t).map fun es =>
      (target / countMass theta t h) * pathCountWeight a theta d t h es).sum = target := by
  rw [sum_mul_map, history_sum_eq_stepMass, all_histories_count ha htheta fuel d t h hd hf]
  field_simp

open scoped BigOperators

/-- A donor-parent pair with different endpoints records its orientation without ambiguity. -/
theorem orientPair_injective {A : Type*} (p : A × A) (hp : p.1 ≠ p.2) :
    Function.Injective (orientPair p) := by
  intro b c h
  cases b <;> cases c
  · rfl
  · exact (hp (congrArg Prod.fst h)).elim
  · exact (hp (congrArg Prod.fst h).symm).elim
  · rfl

/-- Distinct choices of the observable donor orientations give distinct marked networks. -/
theorem markingVector_injective {I : Type*} (p : I → ℕ × ℕ) :
    Function.Injective (markingVector p) := by
  classical
  intro b c h
  funext i
  have hi := congrFun h i.1
  simp only [markingVector, dif_pos i.2] at hi
  exact orientPair_injective (p i.1) i.2 hi

/-- Every orientation of the paired donor endpoints is represented. -/
theorem markingVector_complete {I : Type*} (p v : I → ℕ × ℕ)
    (hv : ∀ i, v i = p i ∨ v i = ((p i).2, (p i).1)) :
    ∃ b : OrientationIndex p → Bool, markingVector p b = v := by
  classical
  let b : OrientationIndex p → Bool := fun i => if v i.1 = p i.1 then false else true
  refine ⟨b, ?_⟩
  funext i
  by_cases hi : (p i).1 ≠ (p i).2
  · simp only [markingVector, dif_pos hi, b]
    by_cases he : v i = p i
    · simp [he, orientPair]
    · have he' : v i = ((p i).2, (p i).1) := (hv i).resolve_left he
      rw [if_neg he]
      exact he'.symm
  · have heq : (p i).1 = (p i).2 := not_ne_iff.mp hi
    simp only [markingVector, dif_neg hi]
    rcases hv i with he | he
    · exact he.symm
    · exact (show p i = ((p i).2, (p i).1) from Prod.ext heq heq.symm).trans he.symm

/-- This is 2^(H-s), where s counts the hybrid donor-foot sibling pairs. -/
theorem distinct_markings {I : Type*} [Fintype I] (p : I → ℕ × ℕ) :
    (Finset.univ.image (markingVector p)).card = 2 ^ Fintype.card (OrientationIndex p) := by
  classical
  rw [Finset.card_image_of_injective _ (markingVector_injective p)]
  simp

/-- Counting marked lifts multiplies the shared density by the exact fibre size. -/
theorem quotient_density {I : Type*} [Fintype I] (p : I → ℕ × ℕ) (density : ℝ) :
    (∑ _b : OrientationIndex p → Bool, density) =
      (2 : ℝ) ^ Fintype.card (OrientationIndex p) * density := by
  classical
  simp [Fintype.card_fun, nsmul_eq_mul]

/-- Parent-time constraints are insensitive to which donor leg is called left. -/
theorem orientPair_temporal {A : Type*} [LinearOrder A] (p : A × A) (b : Bool) (h : A) :
    (h < (orientPair p b).1 ∧ h < (orientPair p b).2) ↔ (h < p.1 ∧ h < p.2) := by
  cases b <;> simp [orientPair, and_comm]

/-- Parent incidence, hence every parent's indegree in the backward graph, is preserved. -/
theorem orientPair_incidence {A : Type*} [DecidableEq A] (p : A × A) (b : Bool) (x : A) :
    (if (orientPair p b).1 = x then 1 else 0 : ℕ) +
      (if (orientPair p b).2 = x then 1 else 0 : ℕ) =
    (if p.1 = x then 1 else 0) + (if p.2 = x then 1 else 0) := by
  cases b <;> simp [orientPair, Nat.add_comm]

/-- Marginalization over the finite orientation fibres preserves total integrated mass. -/
theorem fibre_mass_preserved {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (w : A → ℝ) (key : A → B) : (∑ b, fibreMass w key b) = ∑ a, w a := by
  unfold fibreMass
  rw [Finset.sum_comm]
  simp

/-- Exact reweighting to any desired supported origin-count law, with no unknown constant. -/
theorem retarget_fibre {A B : Type*} [Fintype A] [DecidableEq B]
    (w : A → ℝ) (key : A → B) (old target : B → ℝ) (b : B)
    (hold : fibreMass w key b = old b) (hb : old b ≠ 0) :
    fibreMass (retarget w key old target) key b = target b := by
  unfold fibreMass retarget
  calc
    (∑ x, if key x = b then w x * target (key x) / old (key x) else 0) =
        ∑ x, (if key x = b then w x else 0) * target b / old b := by
      apply Finset.sum_congr rfl
      intro x hx
      by_cases h : key x = b <;> simp [h]
    _ = (∑ x, if key x = b then w x else 0) * target b / old b := by
      rw [← Finset.sum_div, ← Finset.sum_mul]
    _ = old b * target b / old b := by rw [← fibreMass, hold]
    _ = target b := by field_simp

/-- The retargeted prior is normalized across all its different dimensions. -/
theorem retarget_normalized {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (w : A → ℝ) (key : A → B) (old target : B → ℝ)
    (hold : ∀ b, fibreMass w key b = old b) (hpos : ∀ b, old b ≠ 0)
    (htarget : ∑ b, target b = 1) : (∑ x, retarget w key old target x) = 1 := by
  rw [← fibre_mass_preserved (retarget w key old target) key]
  have h : (∑ b, fibreMass (retarget w key old target) key b) = ∑ b, target b := by
    apply Finset.sum_congr rfl
    intro b hb
    exact retarget_fibre w key old target b (hold b) (hpos b)
  exact h.trans htarget

/-- The conditional law is retained in every count class with positive target mass. -/
theorem retarget_conditionals {A B : Type*}
    (w : A → ℝ) (key : A → B) (old target : B → ℝ) (x : A)
    (hold : old (key x) ≠ 0) (htarget : target (key x) ≠ 0) :
    retarget w key old target x / target (key x) = w x / old (key x) := by
  unfold retarget
  field_simp
  <;> ring

end AlloppPriorChallenge
