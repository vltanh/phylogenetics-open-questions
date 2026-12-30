import ScotlandNoise.Noise

namespace ScotlandNoise

theorem constant_vote (b : Bool) (q : Fin 3) : vote (fun _ : Fin 4 => b) q = 0 := by
  cases b <;> fin_cases q <;> decide

theorem cherry_vote {ι : Type*} [DecidableEq ι]
    (i j : ι) (s : Bool) (q : Fin 3) :
    vote (fun k => cherryCharacter i s (j, k)) q =
      if j = i ∧ q = 0 then 1 else 0 := by
  by_cases h : j = i
  · subst j
    cases s <;> fin_cases q <;> simp [vote, supports, cherryCharacter]
  · have hc : (fun k => cherryCharacter i s (j, k)) = (fun _ => false) := by
      funext k
      simp [cherryCharacter, h]
    rw [hc, constant_vote]
    simp [h]

theorem canonical_exactSignal {ι β : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype β] (macroPattern : β → ι → Bool) :
    ExactSignal (canonicalSignal macroPattern) := by
  intro i q
  simp only [votes, Fintype.sum_sum_type, canonicalSignal]
  rw [Fintype.sum_prod_type]
  simp_rw [cherry_vote, constant_vote]
  by_cases hq : q = 0
  · subst q
    simp [Fintype.sum_bool]
  · simp [hq]

theorem canonical_mp_bound {ι β : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype β]
    (B : Tree ι) (macroPattern : β → ι → Bool) (hB : ∀ i, occurrences i B = 1) :
    mpProbability B (canonicalSignal macroPattern) ≤ (255 / 256 : ℝ) ^ Fintype.card ι := by
  exact three_noise_mp_bound B _ hB
    (exactSignal_allowance _ (canonical_exactSignal macroPattern))

theorem canonical_family_exact {ι β : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype β]
    (B : Tree ι) (macroPattern : β → ι → Bool) (hB : ∀ i, occurrences i B = 1) :
    familyProbability B (canonicalSignal macroPattern) = (255 / 256 : ℝ) ^ Fintype.card ι := by
  exact three_noise_family_exact B _ hB (canonical_exactSignal macroPattern)

theorem canonical_character_count {ι β : Type*} [Fintype ι] [Fintype β] :
    Fintype.card ((ι × Bool) ⊕ β) = 2 * Fintype.card ι + Fintype.card β := by
  simp [Fintype.card_sum, Fintype.card_prod, Nat.mul_comm]

theorem full_split_count (r : ℕ) (hr : 2 ≤ r) :
    2 * r + (2 * r - 3) = 4 * r - 3 := by
  omega

theorem label_count {ι : Type*} [Fintype ι] :
    Fintype.card (ι × Fin 4) = 4 * Fintype.card ι := by
  simp [Fintype.card_prod, Nat.mul_comm]

theorem occurrences_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (B : Tree α) (a : α) :
    occurrences (f a) (mapTree f B) = occurrences a B := by
  induction B with
  | leaf b => simp [mapTree, occurrences, hf.eq_iff]
  | fork l r hl hr => simp [mapTree, occurrences, hl, hr]

theorem occurrences_succ_zero {r : ℕ} (B : Tree (Fin r)) :
    occurrences (0 : Fin (r + 1)) (mapTree Fin.succ B) = 0 := by
  induction B with
  | leaf i => simp [mapTree, occurrences]
  | fork l r hl hr => simp [mapTree, occurrences, hl, hr]

theorem comb_unique (r : ℕ) : ∀ i, occurrences i (combBackbone r) = 1 := by
  induction r with
  | zero => intro i; fin_cases i; rfl
  | succ r hr =>
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [combBackbone, occurrences, occurrences_succ_zero]
      · simp [combBackbone, occurrences,
          occurrences_map Fin.succ (Fin.succ_injective _), hr, Ne.symm (Fin.succ_ne_zero j)]

theorem every_size_bound (r : ℕ) {β : Type*} [Fintype β]
    (macroPattern : β → Fin (r + 1) → Bool) :
    mpProbability (combBackbone r) (canonicalSignal macroPattern) ≤
      (255 / 256 : ℝ) ^ (r + 1) := by
  simpa using canonical_mp_bound (combBackbone r) macroPattern (comb_unique r)

end ScotlandNoise
