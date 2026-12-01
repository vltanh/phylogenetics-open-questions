import OneHotPruning.LastMove

namespace OneHotPruning

instance signatureFinite {α : Type*} [DecidableEq α] [Finite α] :
    Finite (Signature α) := by
  apply Finite.of_injective (fun s : Signature α => (s.lo, s.hi))
  intro a b h
  exact Signature.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- The unpruned terminal source semantics: all and only signatures realized by
literal legal paths consuming the two profiles. This definition has no pruning
or retained-state assumption. Transition congruence in Execution justifies the
usual state-merged three-predecessor implementation of this path semantics. -/
noncomputable def terminalCandidates (k : ℕ) :
    Finset (CoveredSignature ((Fin k × Fin 3) × (Fin k × Fin 3))) := by
  classical
  letI := Fintype.ofFinite (CoveredSignature ((Fin k × Fin 3) × (Fin k × Fin 3)))
  exact Finset.univ.filter (fun s => ∃ p, Realizes s.val p)

noncomputable def coveredBlockFamily (k : ℕ) :
    Finset (CoveredSignature ((Fin k × Fin 3) × (Fin k × Fin 3))) := by
  classical
  exact Finset.univ.image (fun x : Fin k → Fin 3 =>
    coveredTimeSignature (stampA x) (stampB x))

theorem coveredBlockFamily_card (k : ℕ) : (coveredBlockFamily k).card = 3 ^ k := by
  classical
  unfold coveredBlockFamily
  rw [Finset.card_image_of_injective]
  · simp
  · intro x y h
    exact blockSignature_injective k (congrArg Subtype.val h)

theorem blockFamily_subset_terminal (k : ℕ) :
    coveredBlockFamily k ⊆ terminalCandidates k := by
  classical
  intro s hs
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hs
  simp only [terminalCandidates, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨trace x, block_realizes x⟩

/-- The whole rational score interval leaves the complete reachable terminal
state set unchanged, with the same exponential cardinality lower bound. -/
theorem terminal_exponential_general (k : ℕ) (hk : 0 < k) (K δ v : ℚ)
    (hδ : 0 < δ) (hv : δ < v) :
    pruneCovered (terminalCandidates k) K δ v = terminalCandidates k ∧
    3 ^ k ≤ (pruneCovered (terminalCandidates k) K δ v).card := by
  classical
  letI : Nonempty (Fin k × Fin 3) := ⟨(⟨0, hk⟩, 0)⟩
  have hp := pruneCovered_identity (terminalCandidates k) K δ v hδ hv
  refine ⟨hp, ?_⟩
  rw [hp, ← coveredBlockFamily_card k]
  exact Finset.card_le_card (blockFamily_subset_terminal k)

/-- The fully pruned source-reachable terminal list contains exponentially many
states. The definition enumerates all legal source paths, not just the chosen
family; hence other competing references and arbitrary ties are included. -/
theorem terminal_exponential (k : ℕ) (hk : 0 < k) :
    pruneCovered (terminalCandidates k) (7 * ((3 * k) * (3 * k) : ℕ)) 1 2 =
      terminalCandidates k ∧
    3 ^ k ≤
      (pruneCovered (terminalCandidates k) (7 * ((3 * k) * (3 * k) : ℕ)) 1 2).card ∧
    ∀ s ∈ terminalCandidates k, ∃ p, Realizes s.val p := by
  classical
  letI : Nonempty (Fin k × Fin 3) := ⟨(⟨0, hk⟩, 0)⟩
  have hp := pruneCovered_identity (terminalCandidates k)
    (7 * ((3 * k) * (3 * k) : ℕ)) 1 2 (by norm_num) (by norm_num)
  refine ⟨hp, ?_, ?_⟩
  · rw [hp, ← coveredBlockFamily_card k]
    exact Finset.card_le_card (blockFamily_subset_terminal k)
  · intro s hs
    simpa only [terminalCandidates, Finset.mem_filter, Finset.mem_univ, true_and] using hs

end OneHotPruning
