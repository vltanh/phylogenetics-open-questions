module

public import SparsePPS.Process

@[expose] public noncomputable section

namespace SparsePPS

open Finset

/-- A possible receiver can be charged to fresh hits using its descendant leaves. -/
theorem first_hit (n m s a u : ℚ) (hn : 8 ≤ n) (hm : n ≤ 2*m) (hs : 0 ≤ s)
    (ha : 2*a ≤ 5*n) (hu : s*(m-1) ≤ u) : s*a ≤ 7*u := by
  have h : a ≤ 7*(m-1) := by linarith
  linarith [mul_le_mul_of_nonneg_left h hs]

/-- The drift of loss is charged to distinct hits. Only hits beyond the early budget
need a per-request estimate. The process freezes when it leaves the good region. -/
theorem stopped_transfer (K : Insertion) (n H a b c early rate : ℚ)
    (f touch late : ℕ → ℚ) (d start : ℕ) (hn : 0 < n) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hK : Regular K n H) (hs : K.loss start = 0) (ht : touch start = 0)
    (hl : late start = 0) (hcap : ∀ s, touch s ≤ early + late s)
    (hcost : ∀ s, f s ≤ (a+b*touch s+c*K.loss s)/n)
    (hcharge : ∀ s, evolve K K.loss 1 s + 7*touch s ≤ K.loss s + 7*evolve K touch 1 s)
    (hlate : ∀ s, evolve K late 1 s ≤ late s + rate) :
    evolve K f d start ≤ (a + (b+7*c)*(early+d*rate))/n := by
  let g (k : ℕ) (s : ℕ) :=
    (a + c*K.loss s + (-7*c)*touch s + (b+7*c)*(early+late s+k*rate))/n
  have hd (k : ℕ) (s : ℕ) : evolve K f k s ≤ g k s := by
    induction k generalizing s with
    | zero =>
      refine (hcost s).trans (div_le_div_of_nonneg_right ?_ hn.le)
      push_cast
      linarith [mul_le_mul_of_nonneg_left (hcap s) (show 0 ≤ b+7*c by positivity)]
    | succ k ih =>
      have h₁ : change K s K.loss + 7*touch s ≤ K.loss s + 7*change K s touch := hcharge s
      have h₂ : change K s late ≤ late s + rate := hlate s
      refine (hK.compare s ih).trans ?_
      have calcStep : change K s (g k) =
          (a + c*change K s K.loss + (-7*c)*change K s touch +
            (b+7*c)*(early+change K s late+k*rate))/n := by
        let x := a/n+(b+7*c)*(early+k*rate)/n
        have h : g k = fun i => x + (c/n)*K.loss i + (-7*c/n)*touch i + ((b+7*c)/n)*late i := by
          funext i
          unfold g x
          ring
        rw [h]
        have lin (u v : ℕ → ℚ) (z : ℚ) :
            change K s (fun i => u i + z*v i) = change K s u + z*change K s v := by
          simp only [change, sum_add_distrib, ← mul_sum]
          ring
        rw [lin (fun i => x + c/n*K.loss i + -7*c/n*touch i) late,
            lin (fun i => x + c/n*K.loss i) touch, Regular.affine, hK.const]
        unfold x
        ring
      rw [calcStep]
      unfold g
      refine div_le_div_of_nonneg_right ?_ hn.le
      push_cast
      linarith [mul_le_mul_of_nonneg_left h₁ hc,
        mul_le_mul_of_nonneg_left h₂ (show 0 ≤ b+7*c by positivity)]
  simpa only [g, hs, ht, hl, mul_zero, add_zero] using hd d start


/-- Size of a child born at event i, given the conditional second moment of
the living population and exchangeability of its descendants. -/
theorem cohort_size (P : FiniteLaw) (n i : ℚ) (j size : ℕ → ℚ)
    (hi : 0 < i) (hin : i ≤ n) (hj : ∀ k ∈ P.support, 1 ≤ j k)
    (hm : mean P (fun k => (j k - 1 - i/2)^2) ≤ 27*i/8)
    (he : mean P size ≤ 1 + n*mean P (fun k => 1/j k)) :
    mean P size ≤ 59*n/i := by
  have h (k : ℕ) (hk : k ∈ P.support) :
      i*(1/j k) ≤ 4+(16/i)*(j k-1-i/2)^2 := by
    have h₁ := hj k hk
    have hp : 0 < j k := by linarith
    by_cases hbig : i ≤ 4*j k
    · have hleft : i*(1/j k) ≤ 4 := by rw [← mul_div_assoc, mul_one]; exact (div_le_iff₀ hp).mpr hbig
      exact hleft.trans (le_add_of_nonneg_right (by positivity))
    have hleft : i*(1/j k) ≤ i := by
      rw [← mul_div_assoc, mul_one, div_le_iff₀ hp]
      nlinarith
    have hright : i ≤ (16/i)*(j k-1-i/2)^2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hi]
      have hsq := mul_le_mul_of_nonneg_right
        (show i ≤ 4*(1+i/2-j k) by linarith) hi.le
      nlinarith [sq_nonneg (i - 4*(1+i/2-j k))]
    linarith
  have hh := P.mono h
  rw [P.scale, P.add, P.const, P.scale] at hh
  have hmul := mul_le_mul_of_nonneg_left hm (show 0 ≤ 16/i by positivity)
  rw [show (16/i)*(27*i/8) = 54 by field_simp; ring] at hmul
  refine he.trans ((le_div_iff₀ hi).mpr ?_)
  nlinarith [mul_le_mul_of_nonneg_left (show i * mean P (fun k => 1/j k) ≤ 58 by linarith)
    (show 0 ≤ n by linarith)]

/-- Average the conditional bound over tree shapes, with both children of
each late birth charged at their mean size. -/
theorem harmonic_transfer (P : FiniteLaw) (n r a b c : ℚ)
    (risk : ℕ → ℚ) (mass : ℕ → ℕ → ℚ) (late : Finset ℕ)
    (hn : 0 < n) (hr : 0 ≤ r) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hm : ∀ i ∈ late, mean P (mass i) ≤ 118*n/i)
    (hf : ∀ k ∈ P.support, risk k ≤
      (a+(b+7*c)*(2*r+r*(160/n)*(∑ i ∈ late, mass i k)))/n) :
    mean P risk ≤ (a+(b+7*c)*(2*r+18880*r*(∑ i ∈ late, 1/(i : ℚ))))/n := by
  have h := P.mono hf
  rw [P.div, P.add, P.const, P.scale, P.add, P.const, P.scale] at h
  have exch : mean P (fun k => ∑ i ∈ late, mass i k) = ∑ i ∈ late, mean P (mass i) := by
    simp only [mean, mul_sum]
    rw [sum_comm]
  rw [exch] at h
  refine h.trans (div_le_div_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity))) hn.le)
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun i hi => (mul_le_mul_of_nonneg_left (hm i hi)
    (show 0 ≤ r*(160/n) by positivity)).trans_eq ?_
  rw [div_eq_mul_inv (118*n), div_eq_mul_inv 1, one_mul, ← mul_assoc]
  congr 1
  field_simp
  ring


/-- Expected score bound for the stopped insertion process, averaged over initial
tree histories under the cohort mass and conditional score hypotheses. -/
theorem sublinear_rate (P : FiniteLaw) (n a b c : ℚ) (r : ℕ)
    (K : ℕ → Insertion) (H : ℕ → ℚ) (f touch late mass : ℕ → ℕ → ℚ)
    (cohorts : Finset ℕ) (hn : 0 < n) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hm : ∀ i ∈ cohorts, mean P (mass i) ≤ 118*n/i)
    (hK : ∀ k ∈ P.support, Regular (K k) n (H k))
    (h₀ : ∀ k ∈ P.support, (K k).loss 0 = 0 ∧ touch k 0 = 0 ∧ late k 0 = 0)
    (hcap : ∀ k ∈ P.support, ∀ s, touch k s ≤ 2*r + late k s)
    (hcost : ∀ k ∈ P.support, ∀ s,
      f k s ≤ (a+b*touch k s+c*(K k).loss s)/n)
    (hcharge : ∀ k ∈ P.support, ∀ s,
      evolve (K k) (K k).loss 1 s + 7*touch k s ≤ (K k).loss s + 7*evolve (K k) (touch k) 1 s)
    (hlate : ∀ k ∈ P.support, ∀ s,
      evolve (K k) (late k) 1 s ≤ late k s + (160/n)*(∑ i ∈ cohorts, mass i k)) :
    mean P (fun k => evolve (K k) (f k) r 0) ≤
      (a+(b+7*c)*(2*r+18880*r*(∑ i ∈ cohorts, 1/(i : ℚ))))/n := by
  apply harmonic_transfer P n r a b c _ mass cohorts hn (by positivity) hb hc hm
  intro k hk
  obtain ⟨hs,ht,hl⟩ := h₀ k hk
  refine (stopped_transfer (K k) n (H k) a b c (2*r) _ (f k) (touch k) (late k)
    r 0 hn hb hc (hK k hk) hs ht hl (hcap k hk) (hcost k hk) (hcharge k hk)
    (hlate k hk)).trans_eq ?_
  ring

end SparsePPS
