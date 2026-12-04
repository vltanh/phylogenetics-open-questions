import ScotlandNoise.Main

namespace ScotlandNoiseChallenge
open ScotlandNoise

theorem quartet_table :
    ∀ (v : Fin 4 → Bool) (q : Fin 3),
      (localMessage v q).state = (localMessage v 0).state ∧
      (localMessage v q).cost = baseCost v - vote v q := by
  apply ScotlandNoise.quartet_table <;> assumption

theorem family_cost_difference {ι κ : Type*} [Fintype κ]
    (B : ScotlandNoise.Tree ι) (D : κ → (ι × Fin 4) → Bool) (σ : ι → Fin 3) :
    score (familyTree B σ) D = score (trueTree B) D +
      leafSum (fun i => votes D i 0 - votes D i (σ i)) B := by
  apply ScotlandNoise.family_cost_difference <;> assumption

theorem family_optimal_iff {ι κ : Type*} [DecidableEq ι] [Fintype κ]
    (B : ScotlandNoise.Tree ι) (D : κ → (ι × Fin 4) → Bool)
    (hB : ∀ i, occurrences i B = 1) :
    IsFamilyMP B D ↔ ∀ i q, votes D i q ≤ votes D i 0 := by
  apply ScotlandNoise.family_optimal_iff <;> assumption

theorem mp_implies_family {ι κ : Type*} [Fintype κ]
    (B : ScotlandNoise.Tree ι) (D : κ → (ι × Fin 4) → Bool)
    (h : IsMP (trueTree B) D) : IsFamilyMP B D := by
  apply ScotlandNoise.mp_implies_family <;> assumption

theorem unsafe_iff : ∀ w : NoiseBlock,
    ¬localSafe w ↔ (∀ j, supports (w j) 1) ∨ (∀ j, supports (w j) 2) := by
  apply ScotlandNoise.unsafe_iff <;> assumption

theorem local_safe_card : Fintype.card {w : NoiseBlock // localSafe w} = 4080 := by
  apply ScotlandNoise.local_safe_card <;> assumption

theorem three_noise_mp_bound {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (B : ScotlandNoise.Tree ι) (D : κ → (ι × Fin 4) → Bool)
    (hB : ∀ i, occurrences i B = 1) (hD : SignalAllowance D) :
    mpProbability B D ≤ (255 / 256 : ℝ) ^ Fintype.card ι := by
  apply ScotlandNoise.three_noise_mp_bound <;> assumption

theorem three_noise_family_exact {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    (B : ScotlandNoise.Tree ι) (D : κ → (ι × Fin 4) → Bool)
    (hB : ∀ i, occurrences i B = 1) (hD : ExactSignal D) :
    familyProbability B D = (255 / 256 : ℝ) ^ Fintype.card ι := by
  apply ScotlandNoise.three_noise_family_exact <;> assumption

theorem repair_gain_count {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    (B : ScotlandNoise.Tree ι) (D : κ → (ι × Fin 4) → Bool)
    (hB : ∀ i, occurrences i B = 1) (hD : ExactSignal D) (w : ι → NoiseBlock) :
    score (familyTree B (fun i => repair (w i))) (combined D w) =
      score (trueTree B) (combined D w) -
        ((Finset.univ.filter (fun i => ¬localSafe (w i))).card : ℤ) := by
  apply ScotlandNoise.repair_gain_count <;> assumption

theorem survival_tends_to_zero :
    Filter.Tendsto (fun r : ℕ => (255 / 256 : ℝ) ^ r) Filter.atTop (nhds 0) := by
  apply ScotlandNoise.survival_tends_to_zero <;> assumption

theorem canonical_exactSignal {ι β : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype β] (macroPattern : β → ι → Bool) :
    ExactSignal (canonicalSignal macroPattern) := by
  apply ScotlandNoise.canonical_exactSignal <;> assumption

theorem canonical_mp_bound {ι β : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype β]
    (B : ScotlandNoise.Tree ι) (macroPattern : β → ι → Bool) (hB : ∀ i, occurrences i B = 1) :
    mpProbability B (canonicalSignal macroPattern) ≤ (255 / 256 : ℝ) ^ Fintype.card ι := by
  apply ScotlandNoise.canonical_mp_bound <;> assumption

theorem canonical_family_exact {ι β : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype β]
    (B : ScotlandNoise.Tree ι) (macroPattern : β → ι → Bool) (hB : ∀ i, occurrences i B = 1) :
    familyProbability B (canonicalSignal macroPattern) = (255 / 256 : ℝ) ^ Fintype.card ι := by
  apply ScotlandNoise.canonical_family_exact <;> assumption

theorem comb_unique (r : ℕ) : ∀ i, occurrences i (combBackbone r) = 1 := by
  apply ScotlandNoise.comb_unique <;> assumption

theorem every_size_bound (r : ℕ) {β : Type*} [Fintype β]
    (macroPattern : β → Fin (r + 1) → Bool) :
    mpProbability (combBackbone r) (canonicalSignal macroPattern) ≤
      (255 / 256 : ℝ) ^ (r + 1) := by
  apply ScotlandNoise.every_size_bound <;> assumption

theorem canonical_character_count {ι β : Type*} [Fintype ι] [Fintype β] :
    Fintype.card ((ι × Bool) ⊕ β) = 2 * Fintype.card ι + Fintype.card β := by
  apply ScotlandNoise.canonical_character_count <;> assumption

theorem full_split_count (r : ℕ) (hr : 2 ≤ r) :
    2 * r + (2 * r - 3) = 4 * r - 3 := by
  apply ScotlandNoise.full_split_count <;> assumption

theorem label_count {ι : Type*} [Fintype ι] :
    Fintype.card (ι × Fin 4) = 4 * Fintype.card ι := by
  apply ScotlandNoise.label_count <;> assumption

theorem observed_repair_eq {ι κ : Type*} [Fintype κ]
    (D : κ → (ι × Fin 4) → Bool) (hD : ExactSignal D) (w : ι → NoiseBlock) :
    observedRepair (combined D w) = fun i => repair (w i) := by
  apply ScotlandNoise.observed_repair_eq <;> assumption

theorem observed_repair_optimal {ι κ : Type*} [Fintype κ]
    (B : ScotlandNoise.Tree ι) (D : κ → (ι × Fin 4) → Bool) (σ : ι → Fin 3) :
    score (familyTree B (observedRepair D)) D ≤ score (familyTree B σ) D := by
  apply ScotlandNoise.observed_repair_optimal <;> assumption

end ScotlandNoiseChallenge
