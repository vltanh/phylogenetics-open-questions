module
public import FanConflicts.Clusters
public section
open scoped Classical
namespace FanConflicts

/-- Theorem 1. Threshold classes of an admissible matrix form the rooted hierarchy. -/
theorem normalize (n : ℕ) (hn : 2 ≤ n) (D : Matrix n) (hD : admissible D) :
    tree (decode D) ∧ encode (decode D) = rank D ∧
      ∀ o : Observation n, agrees D o ↔ treeAgrees (decode D) o := by
  exact ⟨tree_decode hn D hD, encode_decode D hD, agrees_decode D hD⟩

/-- Theorem 1, inverse. Each standard hierarchy has one normalized code. -/
theorem inverse (n : ℕ) (hn : 2 ≤ n) (H : Hierarchy n) (hH : tree H) :
    admissible (encode H) ∧ rank (encode H) = encode H ∧ decode (encode H) = H := by
  have had := admissible_encode hH
  have hdec := decode_encode hH
  refine ⟨had, ?_, hdec⟩
  rw [← encode_decode _ had, hdec]

private theorem total_eq_of_agrees {n : ℕ} (P Q : Observation n → Prop)
    (H : ∀ o, P o ↔ Q o) (w : Votes n) : total P w = total Q w := by
  simp only [total]
  congr 1
  apply List.map_congr_left
  intro v _
  simp [H v.1]

/-- Corollary 2. Every score fibre has a bijection, including the optimum fibre. -/
theorem score_fibre (n : ℕ) (hn : 2 ≤ n) (w : Votes n) (s : ℕ) :
    Set.BijOn (encode (n := n))
      {H | tree H ∧ total (treeAgrees H) w = s}
      {D | admissible D ∧ rank D = D ∧ total (agrees D) w = s} := by
  refine ⟨?_, ?_, ?_⟩
  · rintro H ⟨hH, hs⟩
    obtain ⟨had, hnorm, hdec⟩ := inverse n hn H hH
    refine ⟨had, hnorm, ?_⟩
    have ht := total_eq_of_agrees _ _ (agrees_decode _ had) w
    rw [hdec] at ht
    exact ht.trans hs
  · rintro H ⟨hH, _⟩ K ⟨hK, _⟩ heq
    simpa only [decode_encode hH, decode_encode hK] using congrArg decode heq
  · rintro D ⟨had, hnorm, hs⟩
    obtain ⟨hH, henc, hagree⟩ := normalize n hn D had
    refine ⟨decode D, ⟨hH, ?_⟩, henc.trans hnorm⟩
    exact (total_eq_of_agrees _ _ hagree w).symm.trans hs

end FanConflicts
