import BHVLastPassage.Model

open Filter MeasureTheory
open scoped BigOperators Topology

namespace BHVLastPassageDraft

theorem fold_signs (radius : ℝ) (initial tested : Fin 3) :
    fold (fun j => if j = initial then radius else 0) tested =
      if tested = initial then radius else -radius := by
  classical
  by_cases h : tested = initial
  · subst tested
    simp [fold]
    ring
  · simp [fold, h]

theorem positive_fold_excludes_face_minimum (loss : ℝ → ℝ) (score : ℝ)
    (normalDerivative : HasDerivWithinAt loss (-2*score) (Set.Ici 0) 0)
    (minimum : ∀ t, 0 ≤ t → loss 0 ≤ loss t) :
    score ≤ 0 := by
  have hm : IsMinOn loss (Set.Ici 0) 0 := fun _ ht => minimum _ ht
  have hv : (1 : ℝ) ∈ posTangentConeAt (Set.Ici 0) 0 := by
    have h0 : (0 : ℝ) ∈ Set.Ici 0 := by simp
    have h1 : (1 : ℝ) ∈ Set.Ici 0 := by simp
    have h : segment ℝ (0 : ℝ) 1 ⊆ Set.Ici 0 := (convex_Ici _).segment_subset h0 h1
    exact mem_posTangentConeAt_of_segment_subset (by simpa using h)
  have h := hm.isLocalMinOn.hasFDerivWithinAt_nonneg normalDerivative.hasFDerivWithinAt hv
  simp at h
  linarith

theorem nonpositive_fold_excludes_refinement (loss : ℝ → ℝ) (score radius : ℝ)
    (rayBound : ∀ t, 0 ≤ t → loss 0 - 2*score*t + t^2 ≤ loss t)
    (radiusPositive : 0 < radius) (rayMinimum : loss radius ≤ loss 0) :
    0 < score := by
  have ht := rayBound radius (le_of_lt radiusPositive)
  by_contra! h
  nlinarith [mul_nonpos_of_nonpos_of_nonneg h (le_of_lt radiusPositive), sq_pos_of_pos radiusPositive]

theorem eventual_local_identity {Ω : Type*}
    (safe resolved crossed : Ω → ℕ → Prop)
    (localIdentity : ∀ sample m, safe sample m → (resolved sample m ↔ crossed sample m))
    (sample : Ω) (eventuallySafe : ∃ n, ∀ m ≥ n, safe sample m) :
    ∃ n, ∀ m ≥ n, resolved sample m ↔ crossed sample m := by
  obtain ⟨k, hk⟩ := eventuallySafe
  exact ⟨k, fun m hm => localIdentity sample m (hk m hm)⟩

theorem future_disagreement_only_if_nonlocal {Ω : Type*}
    (safe resolved crossed : Ω → ℕ → Prop)
    (localIdentity : ∀ sample m, safe sample m → (resolved sample m ↔ crossed sample m))
    (n : ℕ) :
    ((futureEvent resolved n \ futureEvent crossed n) ∪
      (futureEvent crossed n \ futureEvent resolved n)) ⊆
        futureEvent (fun sample m => ¬ safe sample m) n := by
  intro sample h
  rcases h with h | h
  · obtain ⟨⟨m, hm, hr⟩, hc⟩ := h
    exact ⟨m, hm, fun hs => hc ⟨m, hm, (localIdentity sample m hs).mp hr⟩⟩
  · obtain ⟨⟨m, hm, hc⟩, hr⟩ := h
    exact ⟨m, hm, fun hs => hr ⟨m, hm, (localIdentity sample m hs).mpr hc⟩⟩

set_option linter.unusedVariables false in
theorem absolute_probability_discrepancy {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A B failure : Set Ω)
    (measA : MeasurableSet A) (measB : MeasurableSet B) (measFailure : MeasurableSet failure)
    (localization : (A \ B) ∪ (B \ A) ⊆ failure) :
    |(μ A).toReal-(μ B).toReal| ≤ (μ failure).toReal := by
  have finite (s : Set Ω) : μ s ≠ ⊤ := measure_ne_top _ _
  have bound {s t : Set Ω} (hs : s ⊆ t ∪ failure) :
      (μ s).toReal ≤ (μ t).toReal + (μ failure).toReal := by
    have h := (measure_mono (μ := μ) hs).trans (measure_union_le t failure)
    simpa only [ENNReal.toReal_add (finite t) (finite failure)] using
      ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨finite t, finite failure⟩) h
  have hAB : A ⊆ B ∪ failure := by
    intro x hA
    by_cases hB : x ∈ B
    · exact Or.inl hB
    · exact Or.inr (localization (Or.inl ⟨hA, hB⟩))
  have hBA : B ⊆ A ∪ failure := by
    intro x hB
    by_cases hA : x ∈ A
    · exact Or.inl hA
    · exact Or.inr (localization (Or.inr ⟨hB, hA⟩))
  exact abs_sub_le_iff.mpr ⟨by linarith [bound hAB], by linarith [bound hBA]⟩

theorem geometric_tail_sum (beta : ℝ) (positive : 0 < beta) (n : ℕ) :
    (∑' i : ℕ, Real.exp (-beta*((n+i : ℕ) : ℝ))) =
      Real.exp (-beta*n)/(1-Real.exp (-beta)) := by
  have hlt : Real.exp (-beta) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos positive)
  have hs (i : ℕ) : Real.exp (-beta * ((n+i : ℕ) : ℝ)) =
      Real.exp (-beta*n) * Real.exp (-beta) ^ i := by
    rw [Nat.cast_add, mul_add, Real.exp_add, Real.exp_mul_natCast (-beta) i]
  simp_rw [hs]
  have hnorm : ‖Real.exp (-beta)‖ < 1 := by
    simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hlt
  rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hnorm, div_eq_mul_inv]

theorem strict_transfer_of_exponential_bounds (alpha beta : ℝ) (fast : alpha < beta) :
    Tendsto (fun n : ℕ => Real.sqrt n * Real.exp (-(beta-alpha)*n)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2)
    (beta - alpha) (sub_pos.mpr fast)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  simp_rw [Real.sqrt_eq_rpow]
  exact h

theorem four_leaf_counterexample_bounds :
    ((1:ℚ)/100)*12 < 10 ∧ (108:ℚ)/209 < 1 ∧ 3*((1:ℚ)/2)^3 < 1 := by
  norm_num

theorem four_leaf_rate_separation :
    (40 / 100000 : ℝ) * Real.log 40 < 0.002 ∧
    (0.002 : ℝ) < -Real.log 0.9875 ∧
    (0.002 : ℝ) < (1 / 10) * (1 - 1 / 100000) / 2 := by
  have hlog : Real.log (40 : ℝ) < 5 := by
    calc
      Real.log (40 : ℝ) < Real.log (64 : ℝ) := by
        exact Real.strictMonoOn_log (by norm_num) (by norm_num) (by norm_num)
      _ = 6 * Real.log 2 := by
        rw [show (64 : ℝ) = 2 ^ (6 : ℕ) by norm_num, Real.log_pow]
        norm_num
      _ < 5 := by linarith [Real.log_two_lt_d9]
  refine ⟨?_, ?_, by norm_num⟩
  · linarith
  · have h := Real.log_lt_sub_one_of_pos (x := (0.9875 : ℝ)) (by norm_num) (by norm_num)
    linarith

end BHVLastPassageDraft
