import QDSInformation.Defs

namespace QDSInformation

open scoped BigOperators

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! The finite certificates use kernel reduction through `decide`. -/

theorem profiles_distinct : Function.Injective profiles5 := by decide

theorem four_summary_injective : Function.Injective summary4 := by decide

theorem five_summary (i : Fin 6) : summary5 (profiles5 i) = starSummary5 := by
  revert i
  decide

theorem local_separation : ∀ (i : Fin 6) (a b : Fin 5),
    localSeparation5 (profiles5 i) a b = if a = b then 0 else 2 := by decide

theorem five_fiber : ∀ s : Input5,
    summary5 s = starSummary5 ↔ ∃ i : Fin 6, s = profiles5 i := by decide

theorem five_score_formula : ∀ (i : Fin 6) (t : Tree5),
    score5 (profiles5 i) t + (if containsTreeQuartet5 (profiles5 i) t then 1 else 0) = 2 := by
  decide

theorem five_score_bounds : ∀ (i : Fin 6) (t : Tree5),
    1 ≤ score5 (profiles5 i) t ∧ score5 (profiles5 i) t ≤ 2 := by decide

theorem five_optimum : ∀ i : Fin 6, ∃ t : Tree5, score5 (profiles5 i) t = 2 := by
  decide

theorem five_bad_input : ∀ t : Tree5, ∃ i : Fin 6, score5 (profiles5 i) t = 1 := by
  decide

theorem five_score_column : ∀ t : Tree5, ∑ i : Fin 6, score5 (profiles5 i) t = 10 := by
  decide

theorem five_score_row : ∀ i : Fin 6, ∑ t : Tree5, score5 (profiles5 i) t = 25 := by
  decide

theorem five_win_column : ∀ t : Tree5, ∑ i : Fin 6, win5 i t = 4 := by decide

theorem five_win_row : ∀ i : Fin 6, ∑ t : Tree5, win5 i t = 10 := by decide

/-- Every deterministic decoder of the distance table loses half the optimum
on some complete unweighted five-taxon input. -/
theorem deterministic_obstruction (decode : Summary5 → Tree5) :
    ∃ i : Fin 6, score5 (profiles5 i) (decode (summary5 (profiles5 i))) = 1 := by
  obtain ⟨i, hi⟩ := five_bad_input (decode starSummary5)
  exact ⟨i, by rw [five_summary i]; exact hi⟩

theorem expected_score_total {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (choose : Ω → Tree5) (hmass : ∑ ω, w ω = 1) :
    ∑ i : Fin 6, expectedScore5 w choose i = 10 := by
  classical
  unfold expectedScore5
  rw [Finset.sum_comm]
  calc
    (∑ ω, ∑ i : Fin 6, w ω * (score5 (profiles5 i) (choose ω) : ℝ)) =
        ∑ ω, w ω * (∑ i : Fin 6, (score5 (profiles5 i) (choose ω) : ℝ)) := by
      apply Finset.sum_congr rfl
      intro ω hω
      rw [Finset.mul_sum]
    _ = ∑ ω, w ω * 10 := by
      apply Finset.sum_congr rfl
      intro ω hω
      have h : (∑ i : Fin 6, (score5 (profiles5 i) (choose ω) : ℝ)) = 10 := by
        exact_mod_cast five_score_column (choose ω)
      rw [h]
    _ = 10 := by rw [← Finset.sum_mul, hmass]; norm_num

theorem expected_win_total {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (choose : Ω → Tree5) (hmass : ∑ ω, w ω = 1) :
    ∑ i : Fin 6, expectedWin5 w choose i = 4 := by
  classical
  unfold expectedWin5
  rw [Finset.sum_comm]
  calc
    (∑ ω, ∑ i : Fin 6, w ω * (win5 i (choose ω) : ℝ)) =
        ∑ ω, w ω * (∑ i : Fin 6, (win5 i (choose ω) : ℝ)) := by
      apply Finset.sum_congr rfl
      intro ω hω
      rw [Finset.mul_sum]
    _ = ∑ ω, w ω * 4 := by
      apply Finset.sum_congr rfl
      intro ω hω
      have h : (∑ i : Fin 6, (win5 i (choose ω) : ℝ)) = 4 := by
        exact_mod_cast five_win_column (choose ω)
      rw [h]
    _ = 4 := by rw [← Finset.sum_mul, hmass]; norm_num

theorem randomized_score_bound {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (choose : Ω → Tree5) (hmass : ∑ ω, w ω = 1) :
    ∃ i : Fin 6, expectedScore5 w choose i ≤ (5 : ℝ) / 3 := by
  classical
  by_contra hn
  push_neg at hn
  have hstrict : (∑ _i : Fin 6, (5 : ℝ) / 3) <
      ∑ i : Fin 6, expectedScore5 w choose i :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hn i)
  have htotal := expected_score_total w choose hmass
  norm_num at hstrict
  linarith

theorem randomized_win_bound {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (choose : Ω → Tree5) (hmass : ∑ ω, w ω = 1) :
    ∃ i : Fin 6, expectedWin5 w choose i ≤ (2 : ℝ) / 3 := by
  classical
  by_contra hn
  push_neg at hn
  have hstrict : (∑ _i : Fin 6, (2 : ℝ) / 3) <
      ∑ i : Fin 6, expectedWin5 w choose i :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hn i)
  have htotal := expected_win_total w choose hmass
  norm_num at hstrict
  linarith

theorem uniform_score_attains (i : Fin 6) :
    expectedScore5 (fun _ : Tree5 => (1 : ℝ) / 15) id i = (5 : ℝ) / 3 := by
  unfold expectedScore5
  simp only [id_eq]
  rw [← Finset.mul_sum]
  have h : (∑ t : Tree5, (score5 (profiles5 i) t : ℝ)) = 25 := by
    exact_mod_cast five_score_row i
  rw [h]
  norm_num

theorem uniform_probability :
    (∀ _t : Tree5, 0 ≤ (1 : ℝ) / 15) ∧
      (∑ _t : Tree5, (1 : ℝ) / 15) = 1 := by norm_num

theorem uniform_win_attains (i : Fin 6) :
    expectedWin5 (fun _ : Tree5 => (1 : ℝ) / 15) id i = (2 : ℝ) / 3 := by
  unfold expectedWin5
  simp only [id_eq]
  rw [← Finset.mul_sum]
  have h : (∑ t : Tree5, (win5 i t : ℝ)) = 10 := by
    exact_mod_cast five_win_row i
  rw [h]
  norm_num

theorem block_summary_constant {k : ℕ} (s r : Fin k → Fin 6) :
    blockSummary s = blockSummary r := by
  funext e
  unfold blockSummary
  rw [five_summary (s e.1), five_summary (r e.1)]

theorem block_distance_constant {k : ℕ} (s r : Fin k → Fin 6) :
    blockDistance s = blockDistance r := by
  funext x y
  simp only [blockDistance, local_separation]

theorem block_score_bound {k : ℕ} (s : Fin k → Fin 6) (t : Fin k → Tree5) :
    blockScore s t ≤ 2 * k := by
  calc
    blockScore s t ≤ ∑ _b : Fin k, 2 :=
      Finset.sum_le_sum (fun b _ => (five_score_bounds (s b) (t b)).2)
    _ = 2 * k := by simp [Nat.mul_comm]

theorem block_optimum {k : ℕ} (s : Fin k → Fin 6) :
    ∃ t : Fin k → Tree5, blockScore s t = 2 * k := by
  classical
  choose t ht using fun b : Fin k => five_optimum (s b)
  refine ⟨t, ?_⟩
  simp [blockScore, ht, Nat.mul_comm]

theorem block_bad_input {k : ℕ} (t : Fin k → Tree5) :
    ∃ s : Fin k → Fin 6, blockScore s t = k := by
  classical
  choose s hs using fun b : Fin k => five_bad_input (t b)
  refine ⟨s, ?_⟩
  simp [blockScore, hs]

theorem expected_block_decomposition {k : ℕ} {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (choose : Ω → Fin k → Tree5) (s : Fin k → Fin 6) :
    expectedBlockScore w choose s =
      ∑ b : Fin k, expectedScore5 w (fun ω => choose ω b) (s b) := by
  classical
  simp only [expectedBlockScore, blockScore, Nat.cast_sum, Finset.mul_sum,
    expectedScore5]
  exact Finset.sum_comm

theorem randomized_block_bound {k : ℕ} {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (choose : Ω → Fin k → Tree5) (hmass : ∑ ω, w ω = 1) :
    ∃ s : Fin k → Fin 6, expectedBlockScore w choose s ≤ (5 : ℝ) / 3 * k := by
  classical
  choose s hs using fun b : Fin k =>
    randomized_score_bound w (fun ω => choose ω b) hmass
  refine ⟨s, ?_⟩
  rw [expected_block_decomposition]
  calc
    (∑ b : Fin k, expectedScore5 w (fun ω => choose ω b) (s b)) ≤
        ∑ _b : Fin k, (5 : ℝ) / 3 := Finset.sum_le_sum (fun b _ => hs b)
    _ = (5 : ℝ) / 3 * k := by simp [mul_comm]

/-- The same three-quartet trade preserves every pair summary, independently
of the size of the ambient label type and of additional shared quartets. -/
theorem three_quartet_trade {α : Type*} [DecidableEq α]
    (a b c d e x y : α) :
    rawSummary (tradeLeft a b c d e) x y =
      rawSummary (tradeRight a b c d e) x y := by
  simp only [rawSummary, tradeLeft, tradeRight, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, crossMass, pairMass]
  ring

theorem trade_in_common_context {α : Type*} [DecidableEq α]
    (a b c d e x y : α) (Q : List (RawQuartet α)) :
    rawSummary (Q ++ tradeLeft a b c d e) x y =
      rawSummary (Q ++ tradeRight a b c d e) x y := by
  simp only [rawSummary, List.map_append, List.sum_append]
  exact congrArg ((List.map (fun q => crossMass q x y) Q).sum + ·)
    (three_quartet_trade a b c d e x y)

theorem six_summary : summary6 witnessA6 = summary6 witnessB6 := by decide

theorem six_optima_distinct : optimumA6 ≠ optimumB6 := by decide

theorem six_optima_realizable :
    (∃ t : Tree6, signature6 t = optimumA6) ∧
    (∃ t : Tree6, signature6 t = optimumB6) := by decide

theorem six_unique_A : ∀ t : Tree6,
    score6 witnessA6 t ≤ 9 ∧ (score6 witnessA6 t = 9 ↔ signature6 t = optimumA6) := by
  decide

theorem six_unique_B : ∀ t : Tree6,
    score6 witnessB6 t ≤ 9 ∧ (score6 witnessB6 t = 9 ↔ signature6 t = optimumB6) := by
  decide

theorem six_no_common_optimum : ∀ t : Tree6,
    score6 witnessA6 t ≤ 8 ∨ score6 witnessB6 t ≤ 8 := by decide

theorem six_decoder_obstruction (decode : (Pair6 → ℕ) → Tree6) :
    score6 witnessA6 (decode (summary6 witnessA6)) ≤ 8 ∨
      score6 witnessB6 (decode (summary6 witnessB6)) ≤ 8 := by
  rw [← six_summary]
  exact six_no_common_optimum (decode (summary6 witnessA6))

theorem six_optimal_lottery :
    ∃ a b : Tree6, score6 witnessA6 a = 9 ∧ score6 witnessB6 a = 8 ∧
      score6 witnessA6 b = 8 ∧ score6 witnessB6 b = 9 := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := six_optima_realizable
  have cross : ∀ t : Tree6,
      (signature6 t = optimumA6 → score6 witnessB6 t = 8) ∧
      (signature6 t = optimumB6 → score6 witnessA6 t = 8) := by decide
  exact ⟨a, b, (six_unique_A a).2.mpr ha, (cross a).1 ha,
    (cross b).2 hb, (six_unique_B b).2.mpr hb⟩

theorem six_randomized_obstruction {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (decode : (Pair6 → ℕ) → Ω → Tree6)
    (hnonneg : ∀ ω, 0 ≤ w ω) (hmass : ∑ ω, w ω = 1) :
    (∑ ω, w ω * (score6 witnessA6 (decode (summary6 witnessA6) ω) : ℝ)) ≤ 17 / 2 ∨
    (∑ ω, w ω * (score6 witnessB6 (decode (summary6 witnessB6) ω) : ℝ)) ≤ 17 / 2 := by
  rw [← six_summary]
  let t := decode (summary6 witnessA6)
  have bound (ω : Ω) : (score6 witnessA6 (t ω) : ℝ) + score6 witnessB6 (t ω) ≤ 17 := by
    have ha := (six_unique_A (t ω)).1
    have hb := (six_unique_B (t ω)).1
    have hc := six_no_common_optimum (t ω)
    exact_mod_cast (show score6 witnessA6 (t ω) + score6 witnessB6 (t ω) ≤ 17 by omega)
  have total := Finset.sum_le_sum (s := Finset.univ)
    (fun ω _ => mul_le_mul_of_nonneg_left (bound ω) (hnonneg ω))
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hmass, one_mul] at total
  dsimp [t] at total
  by_contra! h
  linarith [h.1, h.2]

end QDSInformation
