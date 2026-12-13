import ThresholdPool.Defs

namespace ThresholdPoolChallenge

open ThresholdPool

theorem stale_upper {m : ℕ} (initial : Candidate m → ℝ)
    (d : Candidate m → Candidate m → ℝ) (prefix suff : List (Candidate m))
    (u : Candidate m) :
    score initial d (prefix ++ suff) u ≤ score initial d prefix u := by
  sorry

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
    (run d tau (m*m + m + 1) (init initial tau)).prefix =
      eager initial d tau m [] := by
  sorry

theorem strict_stop {m : ℕ} (initial : Candidate m → ℝ)
    (d : Candidate m → Candidate m → ℝ) (tau : ℝ) :
    let result := run d tau (m*m + m + 1) (init initial tau)
    ∀ u ∉ result.prefix, score initial d result.prefix u < tau := by
  sorry

theorem upper_queries {m : ℕ} (initial : Candidate m → ℝ)
    (d : Candidate m → Candidate m → ℝ) (tau : ℝ) :
    let result := run d tau (m*m + m + 1) (init initial tau)
    result.queries ≤ pairBound m result.prefix.length := by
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
  sorry

end ThresholdPoolChallenge
