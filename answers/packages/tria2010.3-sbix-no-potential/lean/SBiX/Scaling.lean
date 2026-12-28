import SBiX.Main

namespace SBiX

theorem avg_mul (T : RTree α) (f : α → ℚ) (c : ℚ) :
    T.avg (fun a => c * f a) = c * T.avg f := by
  induction T with
  | leaf a => rfl
  | fork A B hA hB =>
    simp only [RTree.avg, hA, hB]
    rw [← mul_add, mul_div_assoc]

theorem frustration_scaled (d : α → α → ℚ) (k : ℕ) (c : ℚ) (hc : 0 < c)
    (a b e f : α) :
    frustration (scaled d c) k a b e f = c / c ^ k * frustration d k a b e f := by
  unfold frustration scaled
  simp only [← mul_add]
  rw [← mul_min_of_nonneg _ _ hc.le, ← mul_sub, ← mul_add, mul_pow,
      mul_div_mul_comm]
  rw [mul_max_of_nonneg _ _ (div_nonneg hc.le (pow_nonneg hc.le k)), mul_zero]

theorem cost_scaled (d : α → α → ℚ) (k : ℕ) (c : ℚ) (hc : 0 < c)
    (A B C D : RTree α) :
    cost (scaled d c) k A B C D = c / c ^ k * cost d k A B C D := by
  simp only [cost, frustration_scaled d k c hc, avg_mul]

theorem improves_scaled (d : α → α → ℚ) (k : ℕ) (c : ℚ) (hc : 0 < c)
    {T U : ETree α} (h : Improves d k T U) : Improves (scaled d c) k T U := by
  cases h with
  | left A B C D h =>
    apply Improves.left
    rw [cost_scaled d k c hc, cost_scaled d k c hc]
    exact mul_lt_mul_of_pos_left h (div_pos hc (pow_pos hc k))
  | right A B C D h =>
    apply Improves.right
    rw [cost_scaled d k c hc, cost_scaled d k c hc]
    exact mul_lt_mul_of_pos_left h (div_pos hc (pow_pos hc k))

theorem metric_scaled (d : Fin 6 → Fin 6 → ℚ) (hd : StrictMetric d)
    (c : ℚ) (hc : 0 < c) : StrictMetric (scaled d c) := by
  obtain ⟨hz,hs,hp,ht⟩ := hd
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a
    simp only [scaled, hz, mul_zero]
  · intro a b
    simp only [scaled, hs a b]
  · intro a b hab
    exact mul_pos hc (hp a b hab)
  · intro a b e hab hbe hae
    simpa only [scaled, mul_add] using mul_lt_mul_of_pos_left (ht a b e hab hbe hae) hc

/-- An infinite one-parameter family, including metrics at arbitrarily small scale. -/
theorem no_potential_scaled {β : Type*} [Preorder β] (c : ℚ) (hc : 0 < c) :
    StrictMetric (scaled witness c) ∧
      ¬ ∃ F : ETree (Fin 6) → β, DecreasingPotential (scaled witness c) 5 F := by
  refine ⟨metric_scaled witness witness_metric c hc, ?_⟩
  rintro ⟨F,hF⟩
  obtain ⟨h0,h1,h2,h3⟩ := labelled
  have h01 := hF t0 t1 h0 h1 (improves_scaled witness 5 c hc improves01)
  have h12 := hF t1 t2 h1 h2 (improves_scaled witness 5 c hc improves12)
  have h23 := hF t2 t3 h2 h3 (improves_scaled witness 5 c hc improves23)
  have h30 := hF t3 t0 h3 h0 (improves_scaled witness 5 c hc improves30)
  exact (lt_irrefl (F t0)) (lt_trans h30 (lt_trans h23 (lt_trans h12 h01)))

end SBiX
