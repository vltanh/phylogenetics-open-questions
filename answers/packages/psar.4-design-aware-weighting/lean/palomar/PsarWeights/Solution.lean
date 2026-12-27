import Mathlib

open scoped BigOperators
open Classical

namespace PsarWeightsChallenge
noncomputable section


/-- Inclusion mass of one alignment in a finite sample design. -/
def inclusion {Ω T : Type*} [Fintype T]
    (r : T → ℝ) (seen : T → Ω → Bool) (x : Ω) : ℝ :=
  ∑ t, if seen t x then r t else 0

/-- Score of the set of distinct observed alignments, with fixed state weights. -/
def linearScore {Ω T : Type*} [Fintype Ω]
    (seen : T → Ω → Bool) (w h : Ω → ℝ) (t : T) : ℝ :=
  ∑ x, if seen t x then w x * h x else 0

def expectedScore {Ω T : Type*} [Fintype Ω] [Fintype T]
    (r : T → ℝ) (seen : T → Ω → Bool) (w h : Ω → ℝ) : ℝ :=
  ∑ t, r t * linearScore seen w h t

/-- Product mass of finitely many independent, not necessarily identical draws. -/
def drawMass {D Ω : Type*} [Fintype D]
    (q : D → Ω → ℝ) (s : D → Ω) : ℝ := ∏ d, q d (s d)

/-- Whether a draw vector contains an alignment. -/
def hit {D Ω : Type*} [Fintype D] [DecidableEq Ω]
    (s : D → Ω) (x : Ω) : Bool := decide (∃ d, s d = x)

/-- Expected value of a support-only estimator after a nonzero number of Bernoulli draws.
The n=0 value is merely an algebraic extension. -/
def supportExpectation (n : ℕ) (p a b c : ℝ) : ℝ :=
  a * (1-p)^n + b * p^n + c * (1 - (1-p)^n - p^n)

def supportMean (n : ℕ) (p : ℝ) : ℝ := (1 + p^n - (1-p)^n) / 2

/-- Expected value of a support-only estimator after three Bernoulli draws.
The values a,b,c correspond to observed supports {0},{1},{0,1}. -/
def threeSupportExpectation (p a b c : ℝ) : ℝ :=
  a * (1 - p)^3 + b * p^3 + c * (1 - (1 - p)^3 - p^3)

/-- The distinct-support mean for two Bernoulli draws. -/
def twoSupportMean (p : ℝ) : ℝ := p^2 + (1 / 2) * (1 - (1-p)^2 - p^2)

/-- An endpoint-pair mixture: all contexts other than the two endpoints preserve the pair. -/
def pooledPair (a b r s : ℝ) : ℝ := 1 - a - b + a*r + b*s

def endpointPair (a b r s : ℝ) : ℝ := (a*r + b*s) / (a+b)

/-- A probability-weighted sample from its own law targets this two-state ratio. -/
def squaredPair (p : ℝ) : ℝ := p^2 / (p^2 + (1-p)^2)



/-- Proposition 1: finite expectation factors through inclusion probabilities. -/
theorem score_expectation {Ω T : Type*} [Fintype Ω] [Fintype T]
    (r : T → ℝ) (seen : T → Ω → Bool) (w h : Ω → ℝ) :
    expectedScore r seen w h =
      ∑ x, inclusion r seen x * (w x * h x) := by
  unfold expectedScore linearScore inclusion
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t ht
  by_cases hs : seen t x <;> simp [hs]

/-- Theorem 2: the unique fixed linear weights, on positive-inclusion states,
are target mass divided by inclusion mass. -/
theorem unbiased_iff {Ω T : Type*} [Fintype Ω] [Fintype T] [DecidableEq Ω]
    (r : T → ℝ) (seen : T → Ω → Bool) (w p : Ω → ℝ) :
    (∀ h : Ω → ℝ, expectedScore r seen w h = ∑ x, p x * h x) ↔
      ∀ x, inclusion r seen x * w x = p x := by
  constructor
  · intro hall x
    have hh := hall (fun y => if y = x then 1 else 0)
    rw [score_expectation] at hh
    simpa [mul_ite, ite_mul] using hh
  · intro h hobs
    rw [score_expectation]
    apply Finset.sum_congr rfl
    intro x hx
    rw [← mul_assoc, h x]

/-- Corollary 3: Horvitz--Thompson correction for any finite sampling design.
The cover assumption is precisely that positive target mass is observable. -/
theorem ht_unbiased {Ω T : Type*} [Fintype Ω] [Fintype T]
    (r : T → ℝ) (seen : T → Ω → Bool) (p h : Ω → ℝ)
    (hcover : ∀ x, inclusion r seen x = 0 → p x = 0) :
    expectedScore r seen (fun x => p x / inclusion r seen x) h =
      ∑ x, p x * h x := by
  rw [score_expectation]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases hz : inclusion r seen x = 0
  · simp [hz, hcover x hz]
  · field_simp [hz] <;> ring

/-- Corollary 4: missing support cannot be repaired by finite state weights. -/
theorem missing_support_impossible {Ω T : Type*} [Fintype Ω] [Fintype T]
    [DecidableEq Ω] (r : T → ℝ) (seen : T → Ω → Bool) (p : Ω → ℝ)
    (x : Ω) (hx : inclusion r seen x = 0) (hp : p x ≠ 0) :
    ¬ ∃ w : Ω → ℝ, ∀ h : Ω → ℝ,
      expectedScore r seen w h = ∑ y, p y * h y := by
  rintro ⟨w, hw⟩
  have h := (unbiased_iff r seen w p).mp hw x
  rw [hx, zero_mul] at h
  exact hp h.symm

/-- Lemma 5: zeroing one atom removes exactly that atom's mass. -/
theorem removed_atom_sum {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (q : Ω → ℝ) (x : Ω) (hq : ∑ y, q y = 1) :
    (∑ y, if y = x then 0 else q y) = 1 - q x := by
  have hs : (∑ y, if y = x then q y else 0) +
      (∑ y, if y = x then 0 else q y) = 1 := by
    rw [← Finset.sum_add_distrib]
    calc
      (∑ y, ((if y = x then q y else 0) + (if y = x then 0 else q y))) =
          ∑ y, q y := by
            apply Finset.sum_congr rfl
            intro y hy
            by_cases h : y = x <;> simp [h]
      _ = 1 := hq
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at hs
  linarith

/-- Theorem 6: the inclusion probability for independent stratified draws. -/
theorem independent_inclusion {D Ω : Type*} [Fintype D] [Fintype Ω]
    [DecidableEq Ω] (q : D → Ω → ℝ)
    (hq : ∀ d, ∑ x, q d x = 1) (x : Ω) :
    inclusion (drawMass q) hit x = 1 - ∏ d, (1 - q d x) := by
  classical
  have htotal : (∑ s : D → Ω, drawMass q s) = 1 := by
    simp only [drawMass]
    rw [← Fintype.prod_sum]
    simp [hq]
  have hpoint (s : D → Ω) :
      (if hit s x then 0 else drawMass q s) =
        ∏ d, if s d = x then 0 else q d (s d) := by
    by_cases hh : ∃ d, s d = x
    · obtain ⟨d, hd⟩ := hh
      have hp : (∏ e, if s e = x then (0 : ℝ) else q e (s e)) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ d)
        simp [hd]
      simp [hit, show ∃ e, s e = x from ⟨d, hd⟩, hp]
    · have hn : ∀ d, s d ≠ x := by simpa only [not_exists] using hh
      simp [hit, hh, drawMass, hn]
  have hmiss : (∑ s : D → Ω, if hit s x then 0 else drawMass q s) =
      ∏ d, (1 - q d x) := by
    simp_rw [hpoint]
    rw [← Fintype.prod_sum (κ := fun _ : D => Ω) (fun d y => if y = x then 0 else q d y)]
    apply Finset.prod_congr rfl
    intro d hd
    exact removed_atom_sum (q d) x (hq d)
  have hsplit : inclusion (drawMass q) hit x +
      (∑ s : D → Ω, if hit s x then 0 else drawMass q s) = 1 := by
    unfold inclusion
    rw [← Finset.sum_add_distrib]
    calc
      (∑ s : D → Ω, ((if hit s x then drawMass q s else 0) +
          (if hit s x then 0 else drawMass q s))) = ∑ s : D → Ω, drawMass q s := by
            apply Finset.sum_congr rfl
            intro s hs
            by_cases h : hit s x <;> simp [h]
      _ = 1 := htotal
  rw [hmiss] at hsplit
  linarith

/-- Proposition 7: three Bernoulli draws already make the distinct mean biased. -/
theorem distinct_three_bias :
    threeSupportExpectation (1/3) 0 1 (1/2) = 10/27 ∧
    threeSupportExpectation (1/3) 0 1 (1/2) ≠ (1/3 : ℝ) := by
  norm_num [threeSupportExpectation]

/-- The distinct-support mean has an explicit one-step drift. -/
lemma support_mean_step (p : ℝ) (n : ℕ) :
    supportMean (n+2) p - supportMean (n+1) p =
      p * (1-p) / 2 * ((1-p)^n - p^n) := by
  unfold supportMean
  simp only [pow_succ]
  ring

lemma support_mean_strict_step (p : ℝ) (hp : 0 < p) (hp' : p < 1/2)
    (n : ℕ) (hn : 0 < n) : supportMean (n+1) p < supportMean (n+2) p := by
  have hq : 0 < 1-p := by linarith
  have hlt : p^n < (1-p)^n :=
    pow_lt_pow_left₀ (by linarith : p < 1-p) hp.le (by omega)
  have hpos : 0 < p * (1-p) / 2 * ((1-p)^n-p^n) :=
    mul_pos (div_pos (mul_pos hp hq) (by norm_num)) (sub_pos.mpr hlt)
  rw [← support_mean_step] at hpos
  linarith

lemma support_mean_strict_bias (p : ℝ) (hp : 0 < p) (hp' : p < 1/2) :
    ∀ k : ℕ, p < supportMean (k+3) p := by
  intro k
  induction k with
  | zero =>
      have h := support_mean_strict_step p hp hp' 1 (by omega)
      have htwo : supportMean 2 p = p := by unfold supportMean; ring
      simpa [htwo] using h
  | succ k ih =>
      have h := support_mean_strict_step p hp hp' (k+2) (by omega)
      have h' : supportMean (k+3) p < supportMean (k+1+3) p := by
        simpa only [Nat.add_assoc] using h
      exact lt_trans ih h'

/-- Theorem 8: for every n at least three, no distribution-independent rule on
nonempty Bernoulli supports is unbiased at every Bernoulli parameter. -/
theorem no_universal_support_estimator (n : ℕ) (hn : 3 ≤ n) :
    ¬ ∃ a b c : ℝ, ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      supportExpectation n p a b c = p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rintro ⟨a, b, c, h⟩
  have hz : 3+k ≠ 0 := by omega
  have h0 := h 0 (by norm_num) (by norm_num)
  have h1 := h 1 (by norm_num) (by norm_num)
  have hh := h (1/2) (by norm_num) (by norm_num)
  have ht := h (1/3) (by norm_num) (by norm_num)
  norm_num [supportExpectation, hz] at h0 h1
  have hpw : (1/2 : ℝ)^(3+k) < 1/2 := by
    have hsmall : (1/2 : ℝ)^(2+k) < 1 :=
      pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    have heq : 3+k = (2+k)+1 := by omega
    rw [heq, pow_succ]
    nlinarith
  have hfac : 1-2*(1/2 : ℝ)^(3+k) ≠ 0 := by linarith
  have hprod : (c-1/2)*(1-2*(1/2 : ℝ)^(3+k)) = 0 := by
    norm_num [supportExpectation, h0, h1] at hh
    nlinarith [hh]
  have hc : c = 1/2 := by
    have hc0 := (mul_eq_zero.mp hprod).resolve_right hfac
    linarith
  have hid (p : ℝ) : supportExpectation (3+k) p a b c =
      supportMean (3+k) p := by
    rw [h0, h1, hc]
    unfold supportExpectation supportMean
    ring
  rw [hid] at ht
  have hgt := support_mean_strict_bias (1/3) (by norm_num) (by norm_num) k
  have heq : 3+k = k+3 := by omega
  rw [heq] at ht
  linarith

/-- Proposition 9: with two draws, the distinct-support mean is still unbiased. -/
theorem two_draw_exact (p : ℝ) : twoSupportMean p = p := by
  unfold twoSupportMean
  ring

/-- Proposition 10: reweighting posterior draws by the same posterior can change
an event probability from 4/5 to 16/17 at the population level. -/
theorem posterior_double_weighting : squaredPair (4/5) = 16/17 ∧
    squaredPair (4/5) ≠ (4/5 : ℝ) := by
  norm_num [squaredPair]

/-- Proposition 11: the unbiased estimator need not be a probability score;
normalizing it can destroy unbiasedness. One draw has proposal (1/4,3/4),
target (3/4,1/4), and event {first atom}. -/
theorem ht_range_and_ratio_bias :
    ((3/4 : ℝ) / (1/4)) = 3 ∧
    (1/4 : ℝ) * 3 + (3/4) * 0 = 3/4 ∧
    (1/4 : ℝ) * 1 + (3/4) * 0 ≠ 3/4 := by
  norm_num

/-- Proposition 12: source-conditioned pooling and endpoint-conditioned scores. -/
theorem endpoint_decomposition (a b r s : ℝ) (hab : a+b ≠ 0) :
    pooledPair a b r s = 1 - (a+b) + (a+b) * endpointPair a b r s := by
  unfold pooledPair endpointPair
  field_simp [hab] <;> ring

/-- Proposition 13: the inactive mixture mass is a sharp lower bound. -/
theorem pooled_bounds (a b r s : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    1-a-b ≤ pooledPair a b r s ∧ pooledPair a b r s ≤ 1 ∧
      pooledPair a b 0 0 = 1-a-b := by
  have har := mul_nonneg ha hr0
  have hbs := mul_nonneg hb hs0
  have har1 := mul_le_mul_of_nonneg_left hr1 ha
  have hbs1 := mul_le_mul_of_nonneg_left hs1 hb
  unfold pooledPair
  constructor
  · nlinarith
  · constructor
    · nlinarith
    · ring

/-- Proposition 14: endpoint conditioning is bounded when its total weight is positive. -/
theorem endpoint_bounds (a b r s : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 0 < a+b) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ endpointPair a b r s ∧ endpointPair a b r s ≤ 1 := by
  have har := mul_nonneg ha hr0
  have hbs := mul_nonneg hb hs0
  have har1 := mul_le_mul_of_nonneg_left hr1 ha
  have hbs1 := mul_le_mul_of_nonneg_left hs1 hb
  unfold endpointPair
  constructor
  · exact div_nonneg (by linarith) hab.le
  · apply (div_le_iff₀ hab).mpr
    nlinarith

/-- Proposition 15: a sharp 100-context witness. This is the multiplicity-preserving
mixture, not a claim that the original deduplicated score has this same floor. -/
theorem pooled_hundred_witness :
    pooledPair (1/100) (1/100) 0 0 = 49/50 ∧
    endpointPair (1/100) (1/100) 0 0 = 0 := by
  norm_num [pooledPair, endpointPair]

end
end PsarWeightsChallenge
