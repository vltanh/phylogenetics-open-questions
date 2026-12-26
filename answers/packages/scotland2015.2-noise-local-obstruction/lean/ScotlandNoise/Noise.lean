import ScotlandNoise.Fitch

namespace ScotlandNoise

theorem combined_votes {ι κ : Type*} [Fintype κ]
    (D : κ → (ι × Fin 4) → Bool) (w : ι → NoiseBlock) (i : ι) (q : Fin 3) :
    votes (combined D w) i q = votes D i q + noiseVotes (w i) q := by
  simp only [votes, Fintype.sum_sum_type, combined, noiseVotes]

theorem unsafe_iff : ∀ w : NoiseBlock,
    ¬localSafe w ↔ (∀ j, supports (w j) 1) ∨ (∀ j, supports (w j) 2) := by
  decide

theorem repair_table : ∀ w : NoiseBlock,
    (if repair w = 0 then 2 else 0) + noiseVotes w (repair w) -
      (2 + noiseVotes w 0) = if localSafe w then 0 else 1 := by
  decide

theorem observed_repair_table : ∀ w : NoiseBlock,
    bestChoice (2 + noiseVotes w 0) (noiseVotes w 1) (noiseVotes w 2) = repair w := by
  decide

theorem local_safe_card : Fintype.card {w : NoiseBlock // localSafe w} = 4080 := by
  decide

theorem noise_block_card : Fintype.card NoiseBlock = 4096 := by
  norm_num [NoiseBlock, Fintype.card_pi]

theorem exactSignal_allowance {ι κ : Type*} [Fintype κ]
    (D : κ → (ι × Fin 4) → Bool) (h : ExactSignal D) : SignalAllowance D := by
  intro i q
  rw [h i 0, h i q]
  split_ifs <;> norm_num

theorem mp_implies_safe {ι κ : Type*} [DecidableEq ι] [Fintype κ]
    (B : Tree ι) (D : κ → (ι × Fin 4) → Bool)
    (hB : ∀ i, occurrences i B = 1) (hD : SignalAllowance D)
    (w : ι → NoiseBlock) (h : IsMP (trueTree B) (combined D w)) :
    ∀ i, localSafe (w i) := by
  have hf := (family_optimal_iff B (combined D w) hB).1
    (mp_implies_family B (combined D w) h)
  intro i q
  have hv := hf i q
  rw [combined_votes, combined_votes] at hv
  have hs := hD i q
  omega

theorem family_iff_safe {ι κ : Type*} [DecidableEq ι] [Fintype κ]
    (B : Tree ι) (D : κ → (ι × Fin 4) → Bool)
    (hB : ∀ i, occurrences i B = 1) (hD : ExactSignal D)
    (w : ι → NoiseBlock) :
    IsFamilyMP B (combined D w) ↔ ∀ i, localSafe (w i) := by
  rw [family_optimal_iff B (combined D w) hB]
  constructor
  · intro h i q
    have hv := h i q
    rw [combined_votes, combined_votes, hD i q, hD i 0] at hv
    by_cases hq : q = 0
    · subst q; omega
    · simpa [hq, add_comm] using hv
  · intro h i q
    rw [combined_votes, combined_votes, hD i q, hD i 0]
    by_cases hq : q = 0
    · subst q; simp
    · simpa [hq, add_comm] using h i q

theorem observed_repair_eq {ι κ : Type*} [Fintype κ]
    (D : κ → (ι × Fin 4) → Bool) (hD : ExactSignal D) (w : ι → NoiseBlock) :
    observedRepair (combined D w) = fun i => repair (w i) := by
  funext i
  unfold observedRepair
  rw [combined_votes, combined_votes, combined_votes, hD i 0, hD i 1, hD i 2]
  simpa using observed_repair_table (w i)

def safeEquiv {ι : Type*} :
    {w : ι → NoiseBlock // ∀ i, localSafe (w i)} ≃
      (ι → {w : NoiseBlock // localSafe w}) where
  toFun w i := ⟨w.1 i, w.2 i⟩
  invFun f := ⟨fun i => (f i).1, fun i => (f i).2⟩
  left_inv w := by cases w; rfl
  right_inv f := by funext i; rfl

theorem all_safe_card {ι : Type*} [Fintype ι] :
    Nat.card {w : ι → NoiseBlock // ∀ i, localSafe (w i)} =
      4080 ^ Fintype.card ι := by
  classical
  rw [Nat.card_congr (safeEquiv (ι := ι)), Nat.card_eq_fintype_card, Fintype.card_fun,
    local_safe_card]

theorem all_noise_card {ι : Type*} [Fintype ι] :
    Nat.card (ι → NoiseBlock) = 4096 ^ Fintype.card ι := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, noise_block_card]

theorem survival_fraction (r : ℕ) :
    ((4080 ^ r : ℕ) : ℝ) / (4096 ^ r : ℕ) = (255 / 256 : ℝ) ^ r := by
  push_cast
  rw [← div_pow]
  congr 1
  norm_num

theorem three_noise_mp_bound {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (B : Tree ι) (D : κ → (ι × Fin 4) → Bool)
    (hB : ∀ i, occurrences i B = 1) (hD : SignalAllowance D) :
    mpProbability B D ≤ (255 / 256 : ℝ) ^ Fintype.card ι := by
  classical
  let f : {w : ι → NoiseBlock // IsMP (trueTree B) (combined D w)} →
      {w : ι → NoiseBlock // ∀ i, localSafe (w i)} :=
    fun w => ⟨w.1, mp_implies_safe B D hB hD w.1 w.2⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    exact congrArg (fun z : {w : ι → NoiseBlock // ∀ i, localSafe (w i)} => z.val) h
  have hc := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_eq_nat_card] at hc
  rw [all_safe_card] at hc
  unfold mpProbability
  rw [Fintype.card_eq_nat_card (α := {w : ι → NoiseBlock // IsMP (trueTree B) (combined D w)}),
    Fintype.card_eq_nat_card (α := ι → NoiseBlock), all_noise_card]
  calc
    _ ≤ ((4080 ^ Fintype.card ι : ℕ) : ℝ) / (4096 ^ Fintype.card ι : ℕ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ = _ := survival_fraction _

theorem three_noise_family_exact {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    (B : Tree ι) (D : κ → (ι × Fin 4) → Bool)
    (hB : ∀ i, occurrences i B = 1) (hD : ExactSignal D) :
    familyProbability B D = (255 / 256 : ℝ) ^ Fintype.card ι := by
  classical
  let e : {w : ι → NoiseBlock // IsFamilyMP B (combined D w)} ≃
      {w : ι → NoiseBlock // ∀ i, localSafe (w i)} :=
    Equiv.subtypeEquivRight (fun w => family_iff_safe B D hB hD w)
  unfold familyProbability
  rw [Fintype.card_eq_nat_card (α := {w : ι → NoiseBlock // IsFamilyMP B (combined D w)}),
    Nat.card_congr e, all_safe_card, Fintype.card_eq_nat_card (α := ι → NoiseBlock),
    all_noise_card]
  exact survival_fraction _

theorem repair_score {ι κ : Type*} [Fintype κ]
    (B : Tree ι) (D : κ → (ι × Fin 4) → Bool)
    (hD : ExactSignal D) (w : ι → NoiseBlock) :
    score (familyTree B (fun i => repair (w i))) (combined D w) =
      score (trueTree B) (combined D w) -
        leafSum (fun i => if localSafe (w i) then 0 else 1) B := by
  rw [family_cost_difference]
  have hleaf : leafSum (fun i => votes (combined D w) i 0 -
      votes (combined D w) i (repair (w i))) B =
      -leafSum (fun i => if localSafe (w i) then 0 else 1) B := by
    have hn : ∀ (f : ι → ℤ), leafSum (fun i => -f i) B = -leafSum f B := by
      intro f
      induction B with
      | leaf i => rfl
      | fork l r hl hr => simp [leafSum, hl, hr, add_comm]
    rw [← hn]
    apply leafSum_congr
    intro i
    rw [combined_votes, combined_votes, hD i 0, hD i (repair (w i))]
    have hr := repair_table (w i)
    simp only [ite_true] at *
    omega
  rw [hleaf]
  ring

theorem survival_tends_to_zero :
    Filter.Tendsto (fun r : ℕ => (255 / 256 : ℝ) ^ r) Filter.atTop (nhds 0) := by
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem repair_gain_count {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    (B : Tree ι) (D : κ → (ι × Fin 4) → Bool)
    (hB : ∀ i, occurrences i B = 1) (hD : ExactSignal D) (w : ι → NoiseBlock) :
    score (familyTree B (fun i => repair (w i))) (combined D w) =
      score (trueTree B) (combined D w) -
        ((Finset.univ.filter (fun i => ¬localSafe (w i))).card : ℤ) := by
  rw [repair_score B D hD w, leafSum_eq_sum _ _ hB]
  congr 1
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : localSafe (w i) <;> simp [h]

end ScotlandNoise
