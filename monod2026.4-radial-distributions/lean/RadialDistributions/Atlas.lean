import RadialDistributions.Chambers

noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory Set

namespace RadialDistributions

theorem spread_neg {E : Type*} [Fintype E] [Nonempty E] (x : E → ℝ) :
    spread (fun e => -x e) = spread x := by
  classical
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
  obtain ⟨b, _, hb⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty x
  rw [spread_eq_of_bounds (fun e => -x e) b a]
  · simp [spread, ha, hb]
  · intro e
    have := Finset.le_sup' x (Finset.mem_univ e)
    rw [ha] at this
    linarith
  · intro e
    have := Finset.inf'_le x (Finset.mem_univ e)
    rw [hb] at this
    linarith

theorem tropicalDistance_symm {E : Type*} [Fintype E] [Nonempty E] (x y : E → ℝ) :
    tropicalDistance x y = tropicalDistance y x := by
  unfold tropicalDistance
  have heq : (fun e => x e - y e) = fun e => -(y e - x e) := by
    funext e
    ring
  rw [heq, spread_neg]

theorem levels_spread {d : ℕ} (x : Fin d → ℝ) : spread (levels x) = variation x := by
  have heq : levels x = anchored x ∘ finSuccEquiv d := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [levels, anchored]
  rw [heq]
  exact spread_comp_surjective (finSuccEquiv d) (finSuccEquiv d).surjective (anchored x)

theorem levels_sub {d : ℕ} (x y : Fin d → ℝ) :
    (fun i => levels x i - levels y i) = levels (fun i => x i - y i) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [levels]

theorem cone_distance {E : Type*} [Fintype E] [Nonempty E] {d : ℕ}
    (rank : E → Fin (d + 1)) (hr : Function.Surjective rank) (x y : Fin d → ℝ) :
    tropicalDistance (embed rank (levels x)) (embed rank (levels y)) =
      variation (fun i => x i - y i) := by
  rw [within_cone_distance rank hr, levels_sub, levels_spread]

theorem orderedCone_iff {d : ℕ} (x : Fin d → ℝ) :
    x ∈ orderedCone d ↔ Monotone x ∧ ∀ i, 0 ≤ x i := by
  constructor
  · intro h
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · exact h (Fin.succ_le_succ_iff.mpr hij)
    · exact h (Fin.zero_le i.succ)
  · rintro ⟨hm, hn⟩ i j hij
    cases i using Fin.cases with
    | zero => cases j using Fin.cases <;> simp [levels, hn]
    | succ a =>
        cases j using Fin.cases with
        | zero => exact (not_le_of_gt (Fin.succ_pos a) hij).elim
        | succ b => exact hm (Fin.succ_le_succ_iff.mp hij)

theorem chart_star_ball {E : Type*} [Fintype E] [Nonempty E] {d : ℕ}
    (rank : E → Fin (d + 1)) (hrank : Function.Surjective rank)
    (r : ℝ) (hr : 0 ≤ r) : chartBall rank (fun _ => 0) r = chamber d r := by
  ext x
  constructor
  · rintro ⟨hc, hd⟩
    have ho := (orderedCone_iff x).mp hc
    refine ⟨ho.1, fun i => ⟨ho.2 i, ?_⟩⟩
    rw [tropicalDistance_symm] at hd
    have hs := star_radius rank hrank (levels x) hc (by simp [levels])
    rw [hs] at hd
    exact (hc (Fin.le_last i.succ)).trans hd
  · rintro ⟨hm, hb⟩
    have hc := (orderedCone_iff x).mpr ⟨hm, fun i => (hb i).1⟩
    refine ⟨hc, ?_⟩
    rw [tropicalDistance_symm, star_radius rank hrank (levels x) hc (by simp [levels])]
    refine Fin.cases ?_ (fun i => ?_) (Fin.last d)
    · simpa [levels] using hr
    · exact (hb i).2

theorem fan_star_ball_volume {J E : Type*} [Fintype J] [Fintype E] [Nonempty E]
    {d : ℕ} (rank : J → E → Fin (d + 1))
    (hsurj : ∀ j, Function.Surjective (rank j)) (r : ℝ) (hr : 0 ≤ r) :
    (d.factorial : ℝ≥0∞) * fanBallVolume rank (fun _ => 0) r =
      (Fintype.card J : ℝ≥0∞) * (ENNReal.ofReal r) ^ d := by
  unfold fanBallVolume
  simp_rw [chart_star_ball _ (hsurj _) r hr]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, mul_comm (d.factorial : ℝ≥0∞), mul_assoc, chamber_volume]

/-- A full variation ball around a strictly separated height vector remains ordered. -/
theorem variation_ball_stays_ordered {d : ℕ} (x y : Fin d → ℝ) (δ r : ℝ)
    (hsep : Separated (levels x) δ) (hrδ : r < δ)
    (hd : variation (fun i => x i - y i) ≤ r) : y ∈ orderedCone d := by
  intro i j hij
  rcases hij.eq_or_lt with rfl | hij
  · exact le_rfl
  · have hs := hsep i j hij
    have he := difference_le_spread (fun k => levels x k - levels y k) j i
    rw [levels_sub, levels_spread] at he
    linarith

theorem other_chart_empty {J E : Type*} [Fintype E] [Nonempty E] {d : ℕ}
    (rank : J → E → Fin (d + 1)) (hinj : Function.Injective rank)
    (j k : J) (hjk : j ≠ k) (hsurj : Function.Surjective (rank j))
    (x : Fin d → ℝ) (δ r : ℝ) (hsep : Separated (levels x) δ)
    (hrδ : r < δ) :
    chartBall (rank k) (embed (rank j) (levels x)) r = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro y ⟨hy, hdist⟩
  have heq := nearby_rank_rigidity (rank j) (rank k) hsurj (levels x) (levels y)
    hy δ hsep (hdist.trans_lt hrδ)
  exact hjk (hinj heq)

theorem own_chart_ball {E : Type*} [Fintype E] [Nonempty E] {d : ℕ}
    (rank : E → Fin (d + 1)) (hsurj : Function.Surjective rank)
    (x : Fin d → ℝ) (δ r : ℝ) (hsep : Separated (levels x) δ)
    (hrδ : r < δ) :
    chartBall rank (embed rank (levels x)) r =
      {y | variation (fun i => x i - y i) ≤ r} := by
  ext y
  simp only [chartBall, Set.mem_setOf_eq, cone_distance rank hsurj]
  exact ⟨And.right, fun h => ⟨variation_ball_stays_ordered x y δ r hsep hrδ h, h⟩⟩

theorem translated_variation_volume {d : ℕ} [NeZero d]
    (x : Fin d → ℝ) (r : ℝ) (hr : 0 ≤ r) :
    volume {y : Fin d → ℝ | variation (fun i => x i - y i) ≤ r} =
      ((d : ℝ≥0∞) + 1) * (ENNReal.ofReal r) ^ d := by
  have heq : {y : Fin d → ℝ | variation (fun i => x i - y i) ≤ r} =
      (fun y : Fin d → ℝ => -y) ⁻¹'
        ((fun y : Fin d → ℝ => x + y) ⁻¹' {z | variation z ≤ r}) := by
    ext y
    rfl
  rw [heq, measure_preimage_neg, measure_preimage_add]
  simpa using variation_ball_volume (E := Fin d) r hr

theorem fan_deep_ball_volume {J E : Type*} [Fintype J] [DecidableEq J]
    [Fintype E] [Nonempty E] {d : ℕ} [NeZero d]
    (rank : J → E → Fin (d + 1)) (hinj : Function.Injective rank)
    (hsurj : ∀ j, Function.Surjective (rank j)) (j : J)
    (x : Fin d → ℝ) (δ r : ℝ) (hsep : Separated (levels x) δ)
    (hr : 0 ≤ r) (hrδ : r < δ) :
    fanBallVolume rank (embed (rank j) (levels x)) r =
      ((d : ℝ≥0∞) + 1) * (ENNReal.ofReal r) ^ d := by
  classical
  unfold fanBallVolume
  rw [Finset.sum_eq_single j]
  · rw [own_chart_ball (rank j) (hsurj j) x δ r hsep hrδ]
    exact translated_variation_volume x r hr
  · intro k _ hkj
    rw [other_chart_empty rank hinj j k (Ne.symm hkj) (hsurj j) x δ r hsep hrδ,
      measure_empty]
  · simp

theorem tropicalDistance_triangle {E : Type*} [Fintype E] [Nonempty E]
    (u v w : E → ℝ) :
    tropicalDistance u w ≤ tropicalDistance u v + tropicalDistance v w := by
  classical
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun e => u e - w e)
  obtain ⟨b, _, hb⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun e => u e - w e)
  have h1 := difference_le_spread (fun e => u e - v e) a b
  have h2 := difference_le_spread (fun e => v e - w e) a b
  change (u a - v a) - (u b - v b) ≤ tropicalDistance u v at h1
  change (v a - w a) - (v b - w b) ≤ tropicalDistance v w at h2
  unfold tropicalDistance spread
  rw [ha, hb]
  linarith

theorem chart_ball_volume_bound {E : Type*} [Fintype E] [Nonempty E]
    {d : ℕ} [NeZero d] (rank : E → Fin (d + 1))
    (hsurj : Function.Surjective rank) (a : E → ℝ) (r : ℝ) (hr : 0 ≤ r) :
    volume (chartBall rank a r) ≤
      ((d : ℝ≥0∞) + 1) * (ENNReal.ofReal (2 * r)) ^ d := by
  classical
  by_cases hne : (chartBall rank a r).Nonempty
  · obtain ⟨x, hx⟩ := hne
    have hsub : chartBall rank a r ⊆ {y | variation (fun i => x i - y i) ≤ 2 * r} := by
      intro y hy
      rw [← cone_distance rank hsurj]
      have ht := tropicalDistance_triangle (embed rank (levels x)) a (embed rank (levels y))
      rw [tropicalDistance_symm (embed rank (levels x)) a] at ht
      linarith [hx.2, hy.2]
    calc
      volume (chartBall rank a r) ≤
          volume {y | variation (fun i => x i - y i) ≤ 2 * r} := measure_mono hsub
      _ = _ := translated_variation_volume x (2 * r) (by positivity)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
    exact zero_le _

theorem fan_ball_volume_bound {J E : Type*} [Fintype J] [Fintype E] [Nonempty E]
    {d : ℕ} [NeZero d] (rank : J → E → Fin (d + 1))
    (hsurj : ∀ j, Function.Surjective (rank j)) (a : E → ℝ) (r : ℝ) (hr : 0 ≤ r) :
    fanBallVolume rank a r ≤ (Fintype.card J : ℝ≥0∞) *
      (((d : ℝ≥0∞) + 1) * (ENNReal.ofReal (2 * r)) ^ d) := by
  unfold fanBallVolume
  calc
    ∑ j, volume (chartBall (rank j) a r) ≤
        ∑ _j : J, ((d : ℝ≥0∞) + 1) * (ENNReal.ofReal (2 * r)) ^ d :=
      Finset.sum_le_sum (fun j _ => chart_ball_volume_bound (rank j) (hsurj j) a r hr)
    _ = _ := by simp [nsmul_eq_mul]

end RadialDistributions
