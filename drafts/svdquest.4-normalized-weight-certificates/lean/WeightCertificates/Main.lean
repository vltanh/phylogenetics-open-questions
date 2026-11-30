import WeightCertificates.Defs

namespace WeightCertificates

open scoped BigOperators

/-- The normalized advantage decreases when the target evidence increases. -/
theorem comparison_antitone_target {a a' b c : ℝ}
    (ha : 0 < a) (haa : a ≤ a') (hb : 0 < b) (hc : 0 < c) :
    comparison a' b c ≤ comparison a b c := by
  have hd : 0 < a + b + c := by linarith
  have hd' : 0 < a' + b + c := by linarith
  unfold comparison
  apply (div_le_div_iff₀ hd' hd).2
  have hp : 0 ≤ (a' - a) * (2 * b + c) :=
    mul_nonneg (sub_nonneg.mpr haa) (by linarith)
  nlinarith

/-- The normalized advantage increases when the rival evidence increases. -/
theorem comparison_monotone_rival {a b b' c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hbb : b ≤ b') (hc : 0 < c) :
    comparison a b c ≤ comparison a b' c := by
  have hd : 0 < a + b + c := by linarith
  have hd' : 0 < a + b' + c := by linarith
  unfold comparison
  apply (div_le_div_iff₀ hd hd').2
  have hp : 0 ≤ (b' - b) * (2 * a + c) :=
    mul_nonneg (sub_nonneg.mpr hbb) (by linarith)
  nlinarith

/-- Lemma 2.1, bound. The unused topology takes the endpoint selected by the numerator's sign. -/
theorem comparison_bound {la ua lb ub lc uc a b c : ℝ}
    (hla : 0 < la) (hlb : 0 < lb) (hlc : 0 < lc)
    (ha : la ≤ a ∧ a ≤ ua) (hb : lb ≤ b ∧ b ≤ ub) (hc : lc ≤ c ∧ c ≤ uc) :
    comparison a b c ≤ comparison la ub (otherEndpoint la ub lc uc) := by
  have ha0 : 0 < a := lt_of_lt_of_le hla ha.1
  have hb0 : 0 < b := lt_of_lt_of_le hlb hb.1
  have hc0 : 0 < c := lt_of_lt_of_le hlc hc.1
  have hub0 : 0 < ub := lt_of_lt_of_le hb0 hb.2
  have huc0 : 0 < uc := lt_of_lt_of_le hc0 hc.2
  calc
    comparison a b c ≤ comparison la b c :=
      comparison_antitone_target hla ha.1 hb0 hc0
    _ ≤ comparison la ub c := comparison_monotone_rival hla hb0 hb.2 hc0
    _ ≤ comparison la ub (otherEndpoint la ub lc uc) := by
      unfold otherEndpoint
      split_ifs with h
      · unfold comparison
        apply (div_le_div_iff₀ (by linarith) (by linarith)).2
        have hp := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hc.1)
        nlinarith
      · have hn : ub < la := lt_of_not_ge h
        unfold comparison
        apply (div_le_div_iff₀ (by linarith) (by linarith)).2
        have hp := mul_nonneg (sub_nonneg.mpr (le_of_lt hn)) (sub_nonneg.mpr hc.2)
        nlinarith

theorem otherEndpoint_mem {a b lo hi : ℝ} (h : lo ≤ hi) :
    lo ≤ otherEndpoint a b lo hi ∧ otherEndpoint a b lo hi ≤ hi := by
  unfold otherEndpoint
  split_ifs
  · exact ⟨le_rfl, h⟩
  · exact ⟨h, le_rfl⟩

theorem third_ne (a b : Fin 3) (h : a ≠ b) :
    third a b ≠ a ∧ third a b ≠ b := by
  fin_cases a <;> fin_cases b <;> first | contradiction | decide

theorem row_sum (r : Row) (a b : Fin 3) (h : a ≠ b) :
    r 0 + r 1 + r 2 = r a + r b + r (third a b) := by
  fin_cases a <;> fin_cases b <;> simp_all [third] <;> ring

theorem weight_difference (r : Row) (a b : Fin 3) (h : a ≠ b) :
    weight r b - weight r a = comparison (r a) (r b) (r (third a b)) := by
  unfold weight comparison
  rw [← sub_div, row_sum r a b h]

theorem rowWitness_inside (lo hi : Row) (hbox : PositiveBox lo hi) (a b : Fin 3) :
    Inside lo hi (rowWitness lo hi a b) := by
  intro j
  unfold rowWitness
  split_ifs
  · exact ⟨le_rfl, (hbox j).2⟩
  · exact ⟨(hbox j).2, le_rfl⟩
  · exact otherEndpoint_mem (hbox j).2

theorem rowBound_self (lo hi : Row) (a : Fin 3) : rowBound lo hi a a = 0 := by
  simp [rowBound]

/-- Lemma 2.1, explicit formula in the original topology coordinates. -/
theorem rowBound_formula (lo hi : Row) (a b : Fin 3) (hab : a ≠ b) :
    rowBound lo hi a b = comparison (lo a) (hi b)
      (otherEndpoint (lo a) (hi b) (lo (third a b)) (hi (third a b))) := by
  unfold rowBound
  rw [weight_difference _ a b hab]
  have hc := third_ne a b hab
  simp [rowWitness, Ne.symm hab, hc.1, hc.2]

/-- Lemma 2.1, sharpness for each normalized three-topology row. -/
theorem normalized_row_sharp (lo hi : Row) (hbox : PositiveBox lo hi) (a b : Fin 3) :
    (∀ r, Inside lo hi r → weight r b - weight r a ≤ rowBound lo hi a b) ∧
      (Inside lo hi (rowWitness lo hi a b) ∧
       weight (rowWitness lo hi a b) b - weight (rowWitness lo hi a b) a =
         rowBound lo hi a b) := by
  refine ⟨?_, rowWitness_inside lo hi hbox a b, rfl⟩
  intro r hr
  by_cases hab : a = b
  · subst b
    simp [rowBound_self]
  · rw [weight_difference r a b hab, rowBound_formula lo hi a b hab]
    exact comparison_bound (hbox a).1 (hbox b).1 (hbox (third a b)).1
      (hr a) (hr b) (hr (third a b))

theorem score_sub {Q T : Type*} [Fintype Q]
    (view : T → Q → Fin 3) (r : Q → Row) (target t : T) :
    score view r t - score view r target =
      ∑ q, (weight (r q) (view t q) - weight (r q) (view target q)) := by
  simp only [score, Finset.sum_sub_distrib]

/-- Theorem 3.1, upper bound for every feasible scenario. -/
theorem advantage_le {Q T : Type*} [Fintype Q]
    (view : T → Q → Fin 3) (lo hi : Q → Row)
    (hbox : ∀ q, PositiveBox (lo q) (hi q)) (target t : T)
    (r : Q → Row) (hr : Feasible lo hi r) :
    score view r t - score view r target ≤ boundScore view lo hi target t := by
  rw [score_sub]
  unfold boundScore
  exact Finset.sum_le_sum fun q _ =>
    (normalized_row_sharp (lo q) (hi q) (hbox q) (view target q) (view t q)).1
      (r q) (hr q)

/-- Theorem 3.1, a single explicit feasible scenario attains the bound for a given rival. -/
theorem advantage_attained {Q T : Type*} [Fintype Q]
    (view : T → Q → Fin 3) (lo hi : Q → Row)
    (hbox : ∀ q, PositiveBox (lo q) (hi q)) (target t : T) :
    ∃ r, Feasible lo hi r ∧
      score view r t - score view r target = boundScore view lo hi target t := by
  let r : Q → Row := fun q => rowWitness (lo q) (hi q) (view target q) (view t q)
  refine ⟨r, ?_, ?_⟩
  · intro q
    exact rowWitness_inside (lo q) (hi q) (hbox q) (view target q) (view t q)
  · rw [score_sub]
    rfl

/-- Theorem 3.2: exact robust uniqueness, including the strict treatment of ties. -/
theorem robust_unique_iff {Q T : Type*} [Fintype Q]
    (C : Finset T) (view : T → Q → Fin 3) (lo hi : Q → Row)
    (hbox : ∀ q, PositiveBox (lo q) (hi q)) (target : T) (_htarget : target ∈ C) :
    RobustUnique C view lo hi target ↔
      ∀ t ∈ C, t ≠ target → boundScore view lo hi target t < 0 := by
  constructor
  · intro h t ht hne
    obtain ⟨r, hr, heq⟩ := advantage_attained view lo hi hbox target t
    have hs := h r hr t ht hne
    linarith
  · intro h r hr t ht hne
    have hb := advantage_le view lo hi hbox target t r hr
    have hs := h t ht hne
    linarith

/-- Theorem 3.2: the non-strict version permits ties under every scenario. -/
theorem robust_optimal_iff {Q T : Type*} [Fintype Q]
    (C : Finset T) (view : T → Q → Fin 3) (lo hi : Q → Row)
    (hbox : ∀ q, PositiveBox (lo q) (hi q)) (target : T) (_htarget : target ∈ C) :
    RobustOptimal C view lo hi target ↔
      ∀ t ∈ C, boundScore view lo hi target t ≤ 0 := by
  constructor
  · intro h t ht
    obtain ⟨r, hr, heq⟩ := advantage_attained view lo hi hbox target t
    have hs := h r hr t ht
    linarith
  · intro h r hr t ht
    have hb := advantage_le view lo hi hbox target t r hr
    have hs := h t ht
    linarith

/-- Lemma 4.1: row shifts, used to export nonnegative weights, preserve every ranking. -/
theorem row_shift {Q T : Type*} [Fintype Q]
    (view : T → Q → Fin 3) (w : Q → Fin 3 → ℝ) (offset : Q → ℝ) (t : T) :
    linearScore view (fun q j => w q j + offset q) t =
      linearScore view w t + ∑ q, offset q := by
  simp [linearScore, Finset.sum_add_distrib]

/-- Lemma 4.2: strictly preferred quartet coordinates distinguish the target globally. -/
theorem pointwise_certificate {Q T : Type*} [Fintype Q]
    (view : T → Q → Fin 3) (w : Q → Fin 3 → ℝ) (target t : T)
    (hweak : ∀ q, w q (view t q) ≤ w q (view target q))
    (hstrict : ∃ q, w q (view t q) < w q (view target q)) :
    linearScore view w t < linearScore view w target := by
  obtain ⟨q, hq⟩ := hstrict
  exact Finset.sum_lt_sum (fun i _ => hweak i) ⟨q, Finset.mem_univ q, hq⟩

/-- Lemma 4.3: positive, strictly decreasing row transforms preserve the correct optimizer.
This is the deterministic implication used by the cited consistency corollary;
it does not formalize a probability model or a new SVD consistency theorem. -/
theorem transformed_scores_prefer {Q T : Type*} [Fintype Q]
    (view : T → Q → Fin 3) (s : Q → Row) (f : Q → ℝ → ℝ) (target t : T)
    (hpos : ∀ q j, 0 < f q (s q j))
    (hanti : ∀ q, StrictAntiOn (f q) (Set.range (s q)))
    (hmin : ∀ q j, j ≠ view target q → s q (view target q) < s q j)
    (hdiff : ∃ q, view t q ≠ view target q) :
    score view (fun q j => f q (s q j)) t <
      score view (fun q j => f q (s q j)) target := by
  have hrow : ∀ q j, j ≠ view target q →
      weight (fun i => f q (s q i)) j <
        weight (fun i => f q (s q i)) (view target q) := by
    intro q j hj
    have hnum := hanti q ⟨view target q, rfl⟩ ⟨j, rfl⟩ (hmin q j hj)
    have hden : 0 < f q (s q 0) + f q (s q 1) + f q (s q 2) := by
      linarith [hpos q 0, hpos q 1, hpos q 2]
    exact div_lt_div_of_pos_right hnum hden
  change linearScore view (fun q j => weight (fun i => f q (s q i)) j) t <
    linearScore view (fun q j => weight (fun i => f q (s q i)) j) target
  apply pointwise_certificate
  · intro q
    by_cases h : view t q = view target q
    · rw [h]
    · exact le_of_lt (hrow q (view t q) h)
  · obtain ⟨q, hq⟩ := hdiff
    exact ⟨q, hrow q (view t q) hq⟩

end WeightCertificates
