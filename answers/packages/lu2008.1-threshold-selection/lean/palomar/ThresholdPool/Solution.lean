import ThresholdPool.Defs

namespace ThresholdPoolChallenge

open ThresholdPool

theorem stale_upper {m : ℕ} (initial : Candidate m → ℝ)
    (d : Candidate m → Candidate m → ℝ) (pivots suff : List (Candidate m))
    (u : Candidate m) :
    score initial d (pivots ++ suff) u ≤ score initial d pivots u := by
  unfold score
  rw [List.foldl_append]
  generalize List.foldl _ _ pivots = b
  induction suff generalizing b with
  | nil => exact le_rfl
  | cons v vs ih =>
    exact (ih (min b (d u v))).trans (min_le_left _ _)

theorem top_at_exact_bound {m : ℕ} (b actual : Candidate m → ℝ)
    (pool : Finset (Candidate m)) (u : Candidate m) (hu : u ∈ pool)
    (hupper : ∀ v ∈ pool, actual v ≤ b v)
    (heq : actual u = b u) (htop : ∀ v ∈ pool, precedes b u v) :
    ∀ v ∈ pool, precedes actual u v := by
  intro v hv
  unfold precedes at htop ⊢
  rcases htop v hv with hlt | ⟨hsame, horder⟩
  · exact Or.inl (lt_of_le_of_lt (hupper v hv) (heq.symm ▸ hlt))
  · have hle : actual v ≤ actual u := by rw [heq, hsame]; exact hupper v hv
    rcases lt_or_eq_of_le hle with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h.symm, horder⟩

theorem exact_order {m : ℕ} (initial : Candidate m → ℝ)
    (d : Candidate m → Candidate m → ℝ) (tau : ℝ) :
    (run d tau (m*m + m + 1) (init initial tau)).pivots =
      eager initial d tau m [] := by
  sorry

theorem strict_stop {m : ℕ} (initial : Candidate m → ℝ)
    (d : Candidate m → Candidate m → ℝ) (tau : ℝ) :
    let result := run d tau (m*m + m + 1) (init initial tau)
    ∀ u ∉ result.pivots, score initial d result.pivots u < tau := by
  sorry

theorem upper_queries {m : ℕ} (initial : Candidate m → ℝ)
    (d : Candidate m → Candidate m → ℝ) (tau : ℝ) :
    let result := run d tau (m*m + m + 1) (init initial tau)
    result.queries ≤ pairBound m result.pivots.length := by
  sorry

theorem all_distinguished_pairs (m k : ℕ) (hk : 0 < k) (hkm : k ≤ m)
    (tau : ℝ) (htau0 : 0 < tau) (htau1 : tau < 1) :
    ∃ initial : Candidate m → ℝ, ∃ d : Candidate m → Candidate m → ℝ,
      (∀ x, initial x ∈ Set.Icc 0 1) ∧
      (∀ x y, d x y ∈ Set.Icc 0 1 ∧ d x y = d y x) ∧
      (eager initial d tau m []).map Fin.val = List.range k ∧
      ∀ x y : Candidate m,
        x < y → x.val < k →
        ∃ replacement ∈ Set.Icc (0 : ℝ) 1,
          eager initial (changePair d x y replacement) tau m [] ≠ eager initial d tau m [] := by
  sorry

theorem covering_equivalence {m : ℕ} (initial : Candidate m → ℝ)
    (d : Candidate m → Candidate m → ℝ) (tau : ℝ) (chosen : Finset (Candidate m)) :
    covers initial d tau chosen ↔
      ∀ u ∉ chosen, score initial d chosen.toList u < tau := by
  have lt_score (u : Candidate m) (xs : List (Candidate m)) (b : ℝ) :
      xs.foldl (fun r v => min r (d u v)) b < tau ↔
        b < tau ∨ ∃ v ∈ xs, d u v < tau := by
    induction xs generalizing b with
    | nil => simp
    | cons v vs ih =>
      rw [List.foldl_cons, ih, min_lt_iff]
      simp [or_and_right, exists_or, or_assoc]
  unfold covers score
  constructor
  · intro h u hu
    rw [lt_score]
    by_cases low : initial u < tau
    · exact Or.inl low
    obtain ⟨v, hv, rfl | near⟩ := h u (le_of_not_gt low)
    · exact (hu hv).elim
    · exact Or.inr ⟨v, Finset.mem_toList.mpr hv, near⟩
  · intro h u hu
    by_cases taken : u ∈ chosen
    · exact ⟨u, taken, Or.inl rfl⟩
    obtain ⟨v, hv, near⟩ := ((lt_score u _ _).mp (h u taken)).resolve_left (not_lt.mpr hu)
    exact ⟨v, Finset.mem_toList.mp hv, Or.inr near⟩

end ThresholdPoolChallenge
