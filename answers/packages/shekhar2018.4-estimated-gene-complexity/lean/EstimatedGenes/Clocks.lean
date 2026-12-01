import EstimatedGenes.Defs

namespace EstimatedGenes

open Finset

/-- Deterministic recurrence in Lemma 2: t_(k+1) ≤ max(t_k,H)+E_k.
The fact that the MSC admits this integrated-hazard recurrence is an explicit model interface. -/
theorem clock_envelope (H : ℝ) (E t : ℕ → ℝ) (m : ℕ)
    (hH : 0 ≤ H) (ht0 : t 0 = 0)
    (hE : ∀ i < m, 0 ≤ E i)
    (hstep : ∀ i < m, t (i + 1) ≤ max (t i) H + E i) :
    ∀ k ≤ m, t k ≤ clockEnvelope H E k := by
  intro k
  induction k with
  | zero =>
      intro _
      simpa [clockEnvelope, ht0] using hH
  | succ k ih =>
      intro hk
      have hkm : k < m := by omega
      have hk0 : k ≤ m := by omega
      have hsum : 0 ≤ ∑ i ∈ range k, E i :=
        Finset.sum_nonneg fun i hi => hE i (lt_trans (mem_range.mp hi) hkm)
      have ht := ih hk0
      have hh : H ≤ clockEnvelope H E k := by
        dsimp [clockEnvelope]
        linarith
      have hmax : max (t k) H ≤ clockEnvelope H E k := max_le ht hh
      calc
        t (k + 1) ≤ max (t k) H + E k := hstep k hkm
        _ ≤ clockEnvelope H E k + E k := add_le_add_right hmax _
        _ = clockEnvelope H E (k + 1) := by simp [clockEnvelope, sum_range_succ]; ring

/-- Event times are monotone when every inter-event clock is nonnegative. -/
theorem event_times_monotone (t E : ℕ → ℝ)
    (hE : ∀ i, 0 ≤ E i) (hstep : ∀ i, E i ≤ t (i + 1) - t i) :
    Monotone t := by
  apply monotone_nat_of_le_succ
  intro i
  have h := hstep i
  have he := hE i
  linarith

/-- Any edge spanning at least one whole coalescence interval is no shorter than
the lower bound on all the interval clocks; terminal edges use a=0. -/
theorem event_span_lower (t E : ℕ → ℝ) (a b : ℕ) (e : ℝ)
    (hab : a < b) (hE : ∀ i, 0 ≤ E i)
    (hmin : ∀ i, e ≤ E i) (hstep : ∀ i, E i ≤ t (i + 1) - t i) :
    e ≤ t b - t a := by
  have hm := event_times_monotone t E hE hstep
  have hb : t (a + 1) ≤ t b := hm (by omega)
  have hs := hstep a
  have he := hmin a
  linarith

/-- Root suppression adds edges and preserves any nonnegative common lower bound. -/
theorem root_suppression_lower (a b e : ℝ)
    (he : 0 ≤ e) (ha : e ≤ a) (hb : e ≤ b) : e ≤ a + b := by
  linarith

/-- The deterministic correlation tolerance used in the finite-sequence argument. -/
theorem clipped_product_lower (u x : ℝ) (hu : 0 ≤ u) (hx : 0 ≤ x) :
    min u 1 * min x 1 ≤ min (u * x) 1 := by
  apply le_min
  · exact mul_le_mul (min_le_left _ _) (min_le_left _ _)
      (le_min hx (by norm_num)) hu
  · have hmu : 0 ≤ min u 1 := le_min hu (by norm_num)
    have hmx : 0 ≤ min x 1 := le_min hx (by norm_num)
    have h := mul_le_mul (min_le_right u 1) (min_le_right x 1) hmx (by norm_num)
    simpa using h

end EstimatedGenes
