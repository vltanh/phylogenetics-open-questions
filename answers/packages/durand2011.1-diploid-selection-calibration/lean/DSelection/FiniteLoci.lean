module

public import DSelection.Main

@[expose] public section

open scoped BigOperators
namespace DSelection

/-! Exact finite independent-locus experiment. All probability calculations below
are finite weighted sums, with an explicit uninformative outcome. -/

/-- The biological model supplies a valid ternary probability vector. -/
theorem selection_trial_valid {a h b x z : ℝ} (ha : 0 < a) (hh : 0 < h)
    (hb : 0 < b) (hx : 0 < x) (hx1 : x < 1) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    validTrial (abba a h b x z, baba a h b x z) := by
  have hw := meanFitness_pos ha hh hb hx hx1
  have hu := ancestral_pos ha hh hx hx1
  have hv := derived_pos hh hb hx hx1
  have hq : 0 < selected a h b x := by unfold selected; positivity
  have hq1 : selected a h b x < 1 := by
    rw [selected, div_lt_one hw]
    have hrest : 0 < (1 - x) * ancestral a h x := by positivity
    unfold meanFitness ancestral at *
    nlinarith
  have hleft : (1 - x) * selected a h b x ≤ 1 - x :=
    mul_le_of_le_one_right (by linarith) hq1.le
  have hright : x * (1 - selected a h b x) ≤ x :=
    mul_le_of_le_one_right hx.le (by linarith)
  have hsum : (1 - x) * selected a h b x + x * (1 - selected a h b x) ≤ 1 := by
    linarith
  unfold validTrial abba baba
  refine ⟨by positivity, by positivity, ?_⟩
  calc
    z * (1 - x) * selected a h b x + z * x * (1 - selected a h b x) =
        z * ((1 - x) * selected a h b x + x * (1 - selected a h b x)) := by ring
    _ ≤ z * 1 := mul_le_mul_of_nonneg_left hsum hz
    _ ≤ 1 := by simpa using hz1

lemma countEval_add (ps : List Trial) (f g : PatternCounts → ℝ) :
    countEval ps (fun c => f c + g c) = countEval ps f + countEval ps g := by
  induction ps generalizing f g with
  | nil => rfl
  | cons p ps ih => simp only [countEval, ih]; ring

lemma countEval_smul (ps : List Trial) (r : ℝ) (f : PatternCounts → ℝ) :
    countEval ps (fun c => r * f c) = r * countEval ps f := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih => simp only [countEval, ih]; ring

lemma countEval_sub (ps : List Trial) (f g : PatternCounts → ℝ) :
    countEval ps (fun c => f c - g c) = countEval ps f - countEval ps g := by
  have h := countEval_add ps f (fun c => -1 * g c)
  rw [countEval_smul ps (-1) g] at h
  simpa only [neg_mul, one_mul, sub_eq_add_neg] using h

lemma table_sum_add (v w : PatternCounts →₀ ℝ) (f : PatternCounts → ℝ) :
    (v + w).sum (fun c p => p * f c) =
      v.sum (fun c p => p * f c) + w.sum (fun c p => p * f c) := by
  exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

lemma table_sum_smul (v : PatternCounts →₀ ℝ) (r : ℝ) (f : PatternCounts → ℝ) :
    (r • v).sum (fun c p => p * f c) = r * v.sum (fun c p => p * f c) := by
  rw [Finsupp.sum_smul_index (fun _ => zero_mul _)]
  simp only [Finsupp.sum, ← Finset.mul_sum, mul_assoc]

lemma table_sum_map (v : PatternCounts →₀ ℝ) (g : PatternCounts → PatternCounts)
    (f : PatternCounts → ℝ) :
    (v.mapDomain g).sum (fun c p => p * f c) = v.sum (fun c p => p * f (g c)) := by
  exact Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

/-- The merged count table agrees with the complete independent ternary experiment
for every payoff, hence for every exact mass, tail and moment. -/
theorem count_table_exact (ps : List Trial) (f : PatternCounts → ℝ) :
    (countPMF ps).sum (fun c p => p * f c) = countEval ps f := by
  induction ps generalizing f with
  | nil => simp [countPMF, countEval]
  | cons p ps ih =>
      simp only [countPMF, table_sum_add, table_sum_smul, table_sum_map, ih, countEval]

/-- Normalization includes the all-uninformative outcome. -/
theorem count_experiment_normalized (ps : List Trial) (r : ℝ) :
    countEval ps (fun _ => r) = r := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [countEval, ih]; unfold trialNull; ring

/-- Valid input probabilities give nonnegative probabilities to all events. -/
theorem count_experiment_nonnegative (ps : List Trial)
    (hp : ∀ p ∈ ps, validTrial p) (f : PatternCounts → ℝ) (hf : ∀ c, 0 ≤ f c) :
    0 ≤ countEval ps f := by
  induction ps generalizing f with
  | nil => exact hf (0, 0)
  | cons p ps ih =>
      have hp0 := hp p (by simp)
      have htail : ∀ q ∈ ps, validTrial q := fun q hq => hp q (by simp [hq])
      have hz : 0 ≤ trialNull p := by unfold trialNull; linarith [hp0.2.2]
      have h0 := ih htail f hf
      have hA := ih htail (fun c => f (countA c)) (fun c => hf (countA c))
      have hB := ih htail (fun c => f (countB c)) (fun c => hf (countB c))
      exact add_nonneg (add_nonneg (mul_nonneg hz h0) (mul_nonneg hp0.1 hA))
        (mul_nonneg hp0.2.1 hB)

lemma bernEval_add (ps : List ℝ) (f g : ℕ → ℝ) :
    bernEval ps (fun m => f m + g m) = bernEval ps f + bernEval ps g := by
  induction ps generalizing f g with
  | nil => rfl
  | cons p ps ih => simp only [bernEval, ih]; ring

lemma bernEval_smul (ps : List ℝ) (r : ℝ) (f : ℕ → ℝ) :
    bernEval ps (fun m => r * f m) = r * bernEval ps f := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih => simp only [bernEval, ih]; ring

lemma bernEval_sub (ps : List ℝ) (f g : ℕ → ℝ) :
    bernEval ps (fun m => f m - g m) = bernEval ps f - bernEval ps g := by
  have h := bernEval_add ps f (fun m => -1 * g m)
  rw [bernEval_smul ps (-1) g] at h
  simpa only [neg_mul, one_mul, sub_eq_add_neg] using h

lemma bernEval_const (ps : List ℝ) (r : ℝ) : bernEval ps (fun _ => r) = r := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [bernEval, ih]; ring

/-- The informative count has the heterogeneous Bernoulli count law. -/
theorem count_total_bernoulli (ps : List Trial) (f : ℕ → ℝ) :
    countEval ps (fun c => f (c.1 + c.2)) = bernEval (ps.map trialInfo) f := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih =>
      have ha : (fun c : PatternCounts => f ((countA c).1 + (countA c).2)) =
          fun c => f (c.1 + c.2 + 1) := by
        funext c; unfold countA; congr 1; omega
      have hb : (fun c : PatternCounts => f ((countB c).1 + (countB c).2)) =
          fun c => f (c.1 + c.2 + 1) := by
        rfl
      rw [countEval, ha, hb, ih f, ih (fun m => f (m + 1)), List.map_cons, bernEval]
      unfold trialNull trialInfo
      ring

lemma bernEval_zero (ps : List ℝ) :
    bernEval ps (fun m => if m = 0 then 1 else 0) = (ps.map (fun p => 1 - p)).prod := by
  induction ps with
  | nil => simp [bernEval]
  | cons p ps ih =>
      have hz : (fun m : ℕ => if m + 1 = 0 then (1 : ℝ) else 0) = fun _ => 0 := by
        funext m; simp
      simp only [bernEval, hz, bernEval_const, ih, List.map_cons, List.prod_cons]
      ring

/-- Exact probability of an undefined sampled ratio. -/
theorem all_uninformative_probability (ps : List Trial) :
    countEval ps (fun c => if c.1 + c.2 = 0 then 1 else 0) = noData ps := by
  rw [count_total_bernoulli ps (fun m => if m = 0 then 1 else 0), bernEval_zero]
  unfold noData trialNull
  simp [List.map_map, trialInfo, sub_sub, Function.comp_def]

lemma noData_bounds (ps : List Trial) (hp : ∀ p ∈ ps, validTrial p) :
    0 ≤ noData ps ∧ noData ps ≤ 1 := by
  induction ps with
  | nil => simp [noData]
  | cons p ps ih =>
      have hp0 := hp p (by simp)
      have htail : ∀ q ∈ ps, validTrial q := fun q hq => hp q (by simp [hq])
      rcases ih htail with ⟨ht0, ht1⟩
      have h0 : 0 ≤ trialNull p := by unfold trialNull; linarith [hp0.2.2]
      have h1 : trialNull p ≤ 1 := by unfold trialNull; linarith [hp0.1, hp0.2.1]
      change 0 ≤ trialNull p * noData ps ∧ trialNull p * noData ps ≤ 1
      refine ⟨mul_nonneg h0 ht0, ?_⟩
      have hprod : trialNull p * noData ps ≤ trialNull p := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left ht1 h0
      exact hprod.trans h1

/-- Conditioning is well defined exactly as used whenever at least one locus
has positive informative probability. Zero-information loci are allowed. -/
theorem nonempty_conditioning_positive (ps : List Trial)
    (hp : ∀ p ∈ ps, validTrial p) (hi : ∃ p ∈ ps, 0 < trialInfo p) :
    0 < 1 - noData ps := by
  induction ps with
  | nil => simp at hi
  | cons p ps ih =>
      have hp0 := hp p (by simp)
      have htail : ∀ q ∈ ps, validTrial q := fun q hq => hp q (by simp [hq])
      rcases noData_bounds ps htail with ⟨ht0, ht1⟩
      have h0 : 0 ≤ trialNull p := by unfold trialNull; linarith [hp0.2.2]
      have h1 : trialNull p ≤ 1 := by unfold trialNull; linarith [hp0.1, hp0.2.1]
      rcases hi with ⟨q, hq, hqi⟩
      rcases List.mem_cons.mp hq with heq | hq
      · subst q
        have hlt : trialNull p < 1 := by unfold trialNull trialInfo at *; linarith
        change 0 < 1 - trialNull p * noData ps
        have hh := mul_le_mul_of_nonneg_left ht1 h0
        nlinarith
      · have ht := ih htail ⟨q, hq, hqi⟩
        change 0 < 1 - trialNull p * noData ps
        have hh := mul_le_mul_of_nonneg_right h1 ht0
        nlinarith

lemma informative_event (ps : List Trial) :
    countEval ps (fun c => if c.1 + c.2 = 0 then 0 else 1) = 1 - noData ps := by
  have heq : (fun c : PatternCounts => if c.1 + c.2 = 0 then (0 : ℝ) else 1) =
      fun c => 1 - (if c.1 + c.2 = 0 then 1 else 0) := by
    funext c; split_ifs <;> ring
  rw [heq, countEval_sub, count_experiment_normalized, all_uninformative_probability]

/-- Exact conditional tails are obtained from the same normalized finite table.
The caller must have `1 - noData ps > 0` to interpret the division conditionally. -/
theorem conditional_tail_table (ps : List Trial) (d : ℝ) :
    conditionalTail ps d =
      (countPMF ps).sum (fun c p => p *
        (if c.1 + c.2 = 0 then 0 else if d ≤ ratioPayoff c then 1 else 0)) /
      (1 - noData ps) := by
  unfold conditionalTail
  rw [count_table_exact]

/-- The usual Poisson-multinomial generating function, derived from the complete
ternary experiment. -/
theorem count_generating_function (ps : List Trial) (u v : ℝ) :
    countEval ps (fun c => u ^ c.1 * v ^ c.2) =
      (ps.map (fun p => trialNull p + p.1 * u + p.2 * v)).prod := by
  induction ps with
  | nil => simp [countEval]
  | cons p ps ih =>
      have ha : (fun c : PatternCounts => u ^ (countA c).1 * v ^ (countA c).2) =
          fun c => u * (u ^ c.1 * v ^ c.2) := by
        funext c; simp only [countA, pow_succ]; ring
      have hb : (fun c : PatternCounts => u ^ (countB c).1 * v ^ (countB c).2) =
          fun c => v * (u ^ c.1 * v ^ c.2) := by
        funext c; simp only [countB, pow_succ]; ring
      rw [countEval, ha, hb, countEval_smul, countEval_smul, ih]
      simp only [List.map_cons, List.prod_cons]
      ring

lemma list_sum_weighted_mix {α : Type} (xs : List α) (w f g : α → ℝ) (a b : ℝ) :
    (xs.map (fun x => w x * (a * f x + b * g x))).sum =
      a * (xs.map (fun x => w x * f x)).sum +
      b * (xs.map (fun x => w x * g x)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring

lemma influenceSum_cons (p : Trial) (ps : List Trial) (r s : ℝ) (f : ℕ → ℝ) :
    influenceSum (p :: ps) r s f =
      (r * p.1 + s * p.2) * bernEval (ps.map trialInfo) (fun m => f (m + 1)) +
      trialNull p * influenceSum ps r s f +
      trialInfo p * influenceSum ps r s (fun m => f (m + 1)) := by
  simp only [influenceSum, leaveOne, List.map_cons, List.sum_cons,
    List.map_map, Function.comp_def, bernEval]
  rw [list_sum_weighted_mix (leaveOne ps) (fun q => r * q.1.1 + s * q.1.2)
    (fun q => bernEval (q.2.map trialInfo) (fun m => f (m + 1)))
    (fun q => bernEval (q.2.map trialInfo) (fun m => f (m + 1 + 1)))
    (1 - trialInfo p) (trialInfo p)]
  unfold trialNull trialInfo
  ring

/-- Leave-one-out identity for any linear signed count and any function of M. -/
theorem finite_score_identity (ps : List Trial) (r s : ℝ) (f : ℕ → ℝ) :
    countEval ps (fun c => (r * (c.1 : ℝ) + s * (c.2 : ℝ)) * f (c.1 + c.2)) =
      influenceSum ps r s f := by
  induction ps generalizing f with
  | nil => simp [countEval, influenceSum, leaveOne]
  | cons p ps ih =>
      let g : ℕ → ℝ := fun m => f (m + 1)
      have ha : (fun c : PatternCounts =>
          (r * ((countA c).1 : ℝ) + s * ((countA c).2 : ℝ)) *
            f ((countA c).1 + (countA c).2)) =
          fun c => (r * (c.1 : ℝ) + s * (c.2 : ℝ)) * g (c.1 + c.2) +
            r * g (c.1 + c.2) := by
        funext c
        have hn : c.1 + 1 + c.2 = c.1 + c.2 + 1 := by omega
        simp only [countA, hn, Nat.cast_add, Nat.cast_one, g]
        ring
      have hb : (fun c : PatternCounts =>
          (r * ((countB c).1 : ℝ) + s * ((countB c).2 : ℝ)) *
            f ((countB c).1 + (countB c).2)) =
          fun c => (r * (c.1 : ℝ) + s * (c.2 : ℝ)) * g (c.1 + c.2) +
            s * g (c.1 + c.2) := by
        funext c
        have hn : c.1 + (c.2 + 1) = c.1 + c.2 + 1 := by omega
        simp only [countB, hn, Nat.cast_add, Nat.cast_one, g]
        ring
      rw [countEval, ha, hb, countEval_add, countEval_add,
        countEval_smul, countEval_smul, count_total_bernoulli]
      rw [ih, ih, influenceSum_cons]
      unfold trialInfo
      dsimp [g]
      ring

/-- One-step signed count recurrence. Taking f to be the indicator of a count
gives the quadratic-time probability/first-moment coefficient algorithm. -/
theorem signed_count_step (p : Trial) (ps : List Trial) (f : ℕ → ℝ) :
    countEval (p :: ps) (fun c => ((c.1 : ℝ) - (c.2 : ℝ)) * f (c.1 + c.2)) =
      trialNull p * countEval ps
        (fun c => ((c.1 : ℝ) - (c.2 : ℝ)) * f (c.1 + c.2)) +
      trialInfo p * countEval ps
        (fun c => ((c.1 : ℝ) - (c.2 : ℝ)) * f (c.1 + c.2 + 1)) +
      trialDelta p * bernEval (ps.map trialInfo) (fun m => f (m + 1)) := by
  have h := influenceSum_cons p ps 1 (-1) f
  rw [← finite_score_identity, ← finite_score_identity, ← finite_score_identity] at h
  simp only [one_mul, neg_mul, sub_eq_add_neg] at h ⊢
  unfold trialDelta
  linarith

/-- Exact expectation of the sampled ratio, conditional on a nonzero denominator.
No ratio-of-expectations approximation is made. -/
theorem sampled_mean_formula (ps : List Trial) :
    sampledMean ps =
      ((leaveOne ps).map (fun q => trialDelta q.1 *
        reciprocalCount (q.2.map trialInfo) 1)).sum / (1 - noData ps) := by
  have h := finite_score_identity ps 1 (-1) (fun m => 1 / (m : ℝ))
  have hfun : (fun c : PatternCounts =>
      (1 * (c.1 : ℝ) + -1 * (c.2 : ℝ)) * (1 / ((c.1 + c.2 : ℕ) : ℝ))) =
      ratioPayoff := by
    funext c; simp [ratioPayoff, div_eq_mul_inv, sub_eq_add_neg]
  rw [hfun] at h
  unfold sampledMean
  rw [h]
  congr 1
  unfold influenceSum reciprocalCount trialDelta
  congr 1
  apply List.map_congr_left
  intro q hq
  congr 1
  · ring
  · congr 1; funext m; simp [Nat.cast_add, add_comm]

/-- The exact expectation weights sum to the probability of observing any pattern. -/
theorem informative_weight_sum (ps : List Trial) :
    ((leaveOne ps).map (fun q => trialInfo q.1 *
      reciprocalCount (q.2.map trialInfo) 1)).sum = 1 - noData ps := by
  have h := finite_score_identity ps 1 1 (fun m => 1 / (m : ℝ))
  have hfun : (fun c : PatternCounts =>
      (1 * (c.1 : ℝ) + 1 * (c.2 : ℝ)) * (1 / ((c.1 + c.2 : ℕ) : ℝ))) =
      fun c => if c.1 + c.2 = 0 then 0 else 1 := by
    funext c
    by_cases hz : c.1 + c.2 = 0
    · simp [hz, ← Nat.cast_add]
    · have hn : ((c.1 + c.2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hz
      rw [ite_eq_right hz]
      simp only [one_mul, ← Nat.cast_add, one_div, mul_inv_cancel₀ hn]
  rw [hfun, informative_event] at h
  rw [h]
  unfold influenceSum reciprocalCount trialInfo
  congr 1
  apply List.map_congr_left
  intro q hq
  congr 1
  · ring
  · congr 1; funext m; simp [Nat.cast_add, add_comm]

lemma bernEval_nonnegative (ps : List ℝ) (hp : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1)
    (f : ℕ → ℝ) (hf : ∀ m, 0 ≤ f m) : 0 ≤ bernEval ps f := by
  induction ps generalizing f with
  | nil => exact hf 0
  | cons p ps ih =>
      have hp0 := hp p (by simp)
      have htail : ∀ q ∈ ps, 0 ≤ q ∧ q ≤ 1 := fun q hq => hp q (by simp [hq])
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hp0.2) (ih htail f hf))
        (mul_nonneg hp0.1 (ih htail (fun m => f (m + 1)) (fun m => hf (m + 1))))

lemma bernEval_positive (ps : List ℝ) (hp : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1)
    (f : ℕ → ℝ) (hf : ∀ m, 0 < f m) : 0 < bernEval ps f := by
  induction ps generalizing f with
  | nil => exact hf 0
  | cons p ps ih =>
      have hp0 := hp p (by simp)
      have htail : ∀ q ∈ ps, 0 ≤ q ∧ q ≤ 1 := fun q hq => hp q (by simp [hq])
      have h0 := ih htail f hf
      have h1 := ih htail (fun m => f (m + 1)) (fun m => hf (m + 1))
      by_cases he : p = 1
      · simpa [bernEval, he] using h1
      · have hq : 0 < 1 - p := sub_pos.mpr (lt_of_le_of_ne hp0.2 he)
        exact add_pos_of_pos_of_nonneg (mul_pos hq h0) (mul_nonneg hp0.1 h1.le)

/-- All leave-one-out weights, and the pair comparison kernel, are strictly positive. -/
theorem reciprocal_weights_positive (ps : List ℝ)
    (hp : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1) :
    0 < reciprocalCount ps 1 ∧ 0 < reciprocalGap ps := by
  constructor
  · apply bernEval_positive ps hp
    intro m; have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    positivity
  · apply bernEval_positive ps hp
    intro m; have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    positivity

lemma reciprocalCount_cons (p : ℝ) (ps : List ℝ) (k : ℕ) :
    reciprocalCount (p :: ps) k = (1 - p) * reciprocalCount ps k +
      p * reciprocalCount ps (k + 1) := by
  unfold reciprocalCount
  simp only [bernEval]
  congr 1
  congr 1
  congr 1
  funext m
  push_cast
  congr 1
  ring

lemma reciprocal_gap_identity (ps : List ℝ) :
    reciprocalCount ps 1 - reciprocalCount ps 2 = reciprocalGap ps := by
  unfold reciprocalCount reciprocalGap
  rw [← bernEval_sub]
  congr 1
  funext m
  have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (m : ℝ) + 2 ≠ 0 := by positivity
  norm_num
  field_simp [h1, h2, show (1 : ℝ) + m ≠ 0 by positivity,
    show (2 : ℝ) + m ≠ 0 by positivity]
  ring

/-- For two distinguished loci, deleting the more informative one increases its
leave-one-out reciprocal weight. `ps` is the collection of all other loci. -/
theorem leave_one_out_difference (p q : ℝ) (ps : List ℝ) :
    reciprocalCount (q :: ps) 1 - reciprocalCount (p :: ps) 1 =
      (p - q) * reciprocalGap ps := by
  rw [reciprocalCount_cons, reciprocalCount_cons, ← reciprocal_gap_identity]
  ring

/-- The remaining-locus count law is independent of how loci are listed. -/
theorem bernoulli_order_invariant (ps qs : List ℝ) (h : ps.Perm qs) (f : ℕ → ℝ) :
    bernEval ps f = bernEval qs f := by
  induction h generalizing f with
  | nil => rfl
  | cons p h ih => simp only [bernEval, ih]
  | swap p q ps => simp only [bernEval]; ring
  | trans h₁ h₂ ih₁ ih₂ => exact (ih₁ f).trans (ih₂ f)

/-- Symmetrized exact bias identity. Here `e` is the leave-one-out reciprocal.
`Z = ∑ tᵢeᵢ` by `informative_weight_sum`. The double sum counts each pair twice. -/
theorem pairwise_bias_identity {ι : Type} [Fintype ι] (t d e : ι → ℝ)
    (hT : (∑ i, t i) ≠ 0) (hZ : (∑ i, t i * e i) ≠ 0) :
    (∑ i, t i * d i * e i) / (∑ i, t i * e i) -
      (∑ i, t i * d i) / (∑ i, t i) =
    (∑ i, ∑ j, t i * t j * (d i - d j) * (e i - e j)) /
      (2 * (∑ i, t i) * (∑ i, t i * e i)) := by
  have hexpand : (∑ i, ∑ j, t i * t j * (d i - d j) * (e i - e j)) =
      2 * ((∑ i, t i) * (∑ i, t i * d i * e i) -
        (∑ i, t i * d i) * (∑ i, t i * e i)) := by
    calc
      _ = ∑ i, ∑ j, ((t i * d i * e i) * t j + t i * (t j * d j * e j) -
          (t i * d i) * (t j * e j) - (t i * e i) * (t j * d j)) := by
            apply Finset.sum_congr rfl
            intro i hi
            apply Finset.sum_congr rfl
            intro j hj
            ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.sum_mul]
        ring
  rw [hexpand]
  field_simp [hT, hZ]

/-- Concordance of local contrasts and exact weights determines the bias sign. -/
theorem concordant_bias_nonnegative {ι : Type} [Fintype ι] (t d e : ι → ℝ)
    (ht : ∀ i, 0 ≤ t i) (hT : 0 < ∑ i, t i) (hZ : 0 < ∑ i, t i * e i)
    (horder : ∀ i j, 0 ≤ (d i - d j) * (e i - e j)) :
    (∑ i, t i * d i) / (∑ i, t i) ≤
      (∑ i, t i * d i * e i) / (∑ i, t i * e i) := by
  apply sub_nonneg.mp
  rw [pairwise_bias_identity t d e (ne_of_gt hT) (ne_of_gt hZ)]
  apply div_nonneg _ (by positivity)
  apply Finset.sum_nonneg
  intro i hi
  apply Finset.sum_nonneg
  intro j hj
  have h := mul_nonneg (mul_nonneg (ht i) (ht j)) (horder i j)
  simpa only [mul_assoc] using h

/-- Under a common diploid fitness triple, local-contrast ordering is explicit. -/
theorem local_contrast_difference {a h b x y : ℝ}
    (hx : derived h b x + ancestral a h x ≠ 0)
    (hy : derived h b y + ancestral a h y ≠ 0) :
    localD a h b x - localD a h b y =
      2 * (a * b - h^2) * (x - y) /
        ((derived h b x + ancestral a h x) * (derived h b y + ancestral a h y)) := by
  unfold localD
  field_simp [hx, hy]
  unfold derived ancestral
  ring

lemma leaveOne_fst_mem {α : Type} (ps : List α) (q : α × List α)
    (hq : q ∈ leaveOne ps) : q.1 ∈ ps := by
  induction ps generalizing q with
  | nil => simp [leaveOne] at hq
  | cons p ps ih =>
      simp only [leaveOne, List.mem_cons, List.mem_map] at hq
      rcases hq with rfl | ⟨r, hr, rfl⟩
      · simp
      · exact List.mem_cons_of_mem p (ih r hr)

/-- Common conditional contrasts make the sampled conditional mean exact for any
number of heterogeneous informative probabilities. -/
theorem common_contrast_sample_mean (ps : List Trial) (d : ℝ)
    (hd : ∀ p ∈ ps, trialDelta p = d * trialInfo p) (hZ : 1 - noData ps ≠ 0) :
    sampledMean ps = d := by
  rw [sampled_mean_formula]
  have hs : ((leaveOne ps).map (fun q => trialDelta q.1 *
      reciprocalCount (q.2.map trialInfo) 1)).sum =
      d * ((leaveOne ps).map (fun q => trialInfo q.1 *
        reciprocalCount (q.2.map trialInfo) 1)).sum := by
    rw [← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro q hq
    rw [hd q.1 (leaveOne_fst_mem ps q hq)]
    ring
  rw [hs, informative_weight_sum]
  exact mul_div_cancel_right₀ d hZ

/-- The two-locus formula includes singly informative and doubly informative cases. -/
theorem two_locus_sample_mean (A B C D : ℝ) :
    sampledMean [(A, B), (C, D)] =
      ((A - B) * (1 - (C + D) / 2) + (C - D) * (1 - (A + B) / 2)) /
        ((A + B) + (C + D) - (A + B) * (C + D)) := by
  norm_num [sampledMean, countEval, ratioPayoff, countA, countB, noData, trialNull]
  congr 1 <;> ring

/-- Exact algebraic family: two loci, one common overdominant fitness triple,
common P3 frequency z, and initial sister frequencies 1/10 and 7/10. -/
theorem biological_two_locus_formulas {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) :
    expectedCountContrast (overdominantPair (7/10) z) = 13/4695 ∧
    1 - noData (overdominantPair (7/10) z) = z * (11268 - 1701 * z) / 16756 ∧
    sampledMean (overdominantPair (7/10) z) = (52 - 189 * z) / (18780 - 2835 * z) := by
  have hden : 0 < 11268 - 1701 * z := by linarith
  have hden' : 0 < 18780 - 2835 * z := by linarith
  have hA : abba 1 2 1 (1/10) z = 171 * z / 1180 := by
    norm_num [abba, selected, meanFitness]; ring
  have hB : baba 1 2 1 (1/10) z = 99 * z / 1180 := by
    norm_num [baba, selected, meanFitness]; ring
  have hC : abba 1 2 1 (7/10) z = 273 * z / 1420 := by
    norm_num [abba, selected, meanFitness]; ring
  have hD : baba 1 2 1 (7/10) z = 357 * z / 1420 := by
    norm_num [baba, selected, meanFitness]; ring
  have hZ : 1 - noData (overdominantPair (7/10) z) =
      z * (11268 - 1701 * z) / 16756 := by
    simp only [overdominantPair, hA, hB, hC, hD, noData, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, trialNull, mul_one]
    ring
  refine ⟨?_, hZ, ?_⟩
  · simp only [expectedCountContrast, overdominantPair, hA, hB, hC, hD,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, contrast]
    apply (div_eq_iff (by positivity)).2
    ring
  · unfold sampledMean
    rw [hZ]
    have hZne : z * (11268 - 1701 * z) / 16756 ≠ 0 := by positivity
    rw [div_eq_div_iff hZne hden'.ne']
    simp only [overdominantPair, hA, hB, hC, hD, countEval, ratioPayoff, countA, countB,
      trialNull]
    norm_num
    ring

/-- The third-population frequency determines the sign of the sampled mean in
this family. The population contrast stays strictly positive. -/
theorem biological_sign_reversal_iff {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) :
    0 < expectedCountContrast (overdominantPair (7/10) z) ∧
    (sampledMean (overdominantPair (7/10) z) < 0 ↔ 52/189 < z) := by
  rcases biological_two_locus_formulas hz hz1 with ⟨hpop, hZ, hmean⟩
  constructor
  · rw [hpop]; norm_num
  · rw [hmean]
    have hden : 0 < 18780 - 2835 * z := by linarith
    rw [div_lt_iff₀ hden]
    constructor <;> intro h <;> linarith

/-- Interior biological witness: every allele frequency is strictly between zero
and one, and all three relative fitnesses are strictly positive. -/
theorem interior_biological_sign_reversal :
    expectedCountContrast (overdominantPair (7/10) (9/10)) = 13/4695 ∧
    sampledMean (overdominantPair (7/10) (9/10)) = -1181/162285 ∧
    1 - noData (overdominantPair (7/10) (9/10)) = 876339/1675600 := by
  rcases biological_two_locus_formulas (z := (9/10 : ℝ)) (by norm_num) (by norm_num)
    with ⟨hpop, hZ, hmean⟩
  refine ⟨hpop, ?_, ?_⟩
  · rw [hmean]; norm_num
  · rw [hZ]; norm_num

end DSelection
