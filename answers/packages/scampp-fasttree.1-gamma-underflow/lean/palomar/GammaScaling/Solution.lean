module

public import GammaScaling.Main

open scoped BigOperators

namespace GammaScaling

public section

theorem zero_category_blocks_stock {k : ℕ} (bexp : ℝ → ℤ) (hzero : bexp 0 = 0)
    (m : Fin k → ℝ) (threshold : ℤ) (hthreshold : threshold < 0)
    (hm : ∃ r, m r = 0) (hlive : survivingPull bexp m threshold) :
    ¬ stockPull bexp m threshold ∧ survivingPull bexp m threshold := by
  refine ⟨?_, hlive⟩
  intro stock
  obtain ⟨r, hr⟩ := hm
  have bad := (show ∀ r, bexp (m r) < threshold from stock) r
  rw [hr, hzero] at bad
  omega

theorem positive_categories_same_rule {k : ℕ} [Nonempty (Fin k)] (bexp : ℝ → ℤ)
    (m : Fin k → ℝ) (threshold : ℤ) (hm : ∀ r, 0 < m r) :
    stockPull bexp m threshold ↔ survivingPull bexp m threshold := by
  unfold stockPull survivingPull
  constructor
  · intro stock
    exact ⟨⟨Classical.choice (inferInstance : Nonempty (Fin k)), hm _⟩,
      fun r _ => stock r⟩
  · intro positive r
    exact positive.2 r (hm r)

theorem zero_pruning_absorbs {a : ℕ} (p : Transition a)
    (v w : StateVector a) (hv : ∀ y, v y = 0) (x : Fin a) :
    evolve p v x = 0 ∧ evolve p v x * w x = 0 := by
  simp [evolve, hv]

theorem shift_preserves_decoded (v : ℝ) (e j : ℤ) :
    decode (decode v (-j)) (e + j) = decode v e := by
  have base_ne_zero : (2 : ℝ) ≠ 0 := by norm_num
  have exponent_sum : -j + (e + j) = e := by omega
  unfold decode
  rw [mul_assoc, ← zpow_add₀ base_ne_zero, exponent_sum]

theorem positive_pruning_message {a : ℕ} (p : Transition a) (v : StateVector a)
    (x : Fin a) (hp : ∀ y, 0 < p x y) (hv : ∀ y, 0 ≤ v y)
    (hex : ∃ y, 0 < v y) : 0 < evolve p v x := by
  obtain ⟨y, hy⟩ := hex
  unfold evolve
  exact Finset.sum_pos' (fun z _ => mul_nonneg (hp z).le (hv z))
    ⟨y, Finset.mem_univ y, mul_pos (hp y) hy⟩

theorem centered_mixture_identity {k : ℕ} (w ell : Fin k → ℝ)
    (live : Finset (Fin k)) (hlive : live.Nonempty) (h : ℝ)
    (hw : ∀ r ∈ live, 0 < w r) :
    centeredMix w ell live h = exactMix w ell live := by
  have positive_sum : 0 < ∑ r ∈ live, w r * Real.exp (ell r) :=
    Finset.sum_pos (fun r hr => mul_pos (hw r hr) (Real.exp_pos _)) hlive
  have factor :
      (∑ r ∈ live, w r * Real.exp (ell r - h)) =
        Real.exp (-h) * ∑ r ∈ live, w r * Real.exp (ell r) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [sub_eq_add_neg, Real.exp_add]
    ring
  unfold centeredMix exactMix
  rw [factor, Real.log_mul (Real.exp_pos _).ne' positive_sum.ne', Real.log_exp]
  ring

end

end GammaScaling
