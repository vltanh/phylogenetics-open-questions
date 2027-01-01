module

public import NNISPRGap.Lift
public import NNISPRGap.Comparisons
public import NNISPRGap.Trap
public import NNISPRGap.Fast
public import NNISPRGap.Metropolis

@[expose] public noncomputable section

namespace NNISPRGap

private theorem escape_time {n t : ℕ} {g : ℝ} (hn : 1 ≤ (n : ℝ))
    (hg : 256 * (n : ℝ)^2 ≤ g) (ht : (t : ℝ) ≤ Real.exp (g / 2)) :
    1/2 ≤ 1 - (2 * (n : ℝ) * t + 1) * Real.exp (-g) := by
  have hn₂ : (n : ℝ) ≤ (n : ℝ)^2 := le_self_pow₀ hn (by decide)
  have he : 1 ≤ Real.exp (g / 2) := Real.one_le_exp (by linarith only [hg, hn, hn₂])
  suffices (2 * (n : ℝ) * t + 1) * Real.exp (-g) ≤ 1/2 by linarith only [this]
  calc
    _ ≤ (2 * (n : ℝ) + 1) * Real.exp (g / 2) * Real.exp (-g) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      linarith only [he, mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2 * (n : ℝ))]
    _ = (2 * (n : ℝ) + 1) * Real.exp (-(g / 2)) := by
      rw [mul_assoc, ← Real.exp_add, show g / 2 + -g = -(g / 2) by ring]
    _ ≤ _ := by
      rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
      linarith only [hn, hn₂, hg, Real.add_one_le_exp (g / 2)]

/-- **Main theorem** (`thm:main`). Simultaneous total variation estimates for every covered target on the frequency event. -/
theorem mixing_separation {Ω E X R : Type} [Fintype Ω] [Fintype E] [Fintype R]
    [Fintype X] [DecidableEq Ω] {n N : ℕ}
    (G : Construction Ω E X R n) (q : Scale n) (hN : abundant q N)
    {d : Fin N → X} (hd : good G.D q d) {w : Distribution Ω}
    (hw : ∀ x, covered q (G.F x) d (w x)) :
    separated G w (gap q N) := by
  obtain ⟨htrap, hboundary, hstep⟩ := local_edits G q
  obtain ⟨hpos, hrange⟩ := log_range G q hN hd hw
  have hg := (enough q hN).2
  have hi : improves w (G.lift mode) G.k (gap q N) := by
    intro x hx
    obtain ⟨y, ⟨B, hxB, hB, hyB⟩, he⟩ := hstep x hx
    exact ⟨B, hxB, hB, y, hyB, log_gain G q hN hd hw he⟩
  have hn : 0 < n := lt_of_lt_of_le (by decide : 0 < 5) q.nodes
  obtain ⟨hheat, hstat, hmix⟩ := fast (D := 256) hn (by decide) hpos G.bath hg hi
    (by simpa using hrange)
  obtain ⟨hmh, hms, hmm⟩ := metropolis_mixes (D := 256) hn (by decide) hpos G.bath hg hi
    (by simpa using hrange)
  refine ⟨hpos, normalized_pmf hpos (G.lift mode), hheat, hstat, hmix, hmh, hms, hmm, ?_⟩
  intro P hP hs hl t ht
  exact (escape_time (scale_bounds q).1 hg ht).trans
    (slow hpos hP hs G.away G.degree hl (fun y hy ↦ log_gain G q hN hd hw (hboundary y hy))
      (log_gain G q hN hd hw htrap) t)

end NNISPRGap
