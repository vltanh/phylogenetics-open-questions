import QDSInformation.Main

namespace QDSInformationChallenge
open QDSInformation
open scoped BigOperators

theorem profiles_distinct : Function.Injective profiles5 := by
  apply QDSInformation.profiles_distinct <;> assumption

theorem four_summary_injective : Function.Injective summary4 := by
  apply QDSInformation.four_summary_injective <;> assumption

theorem five_summary (i : Fin 6) : summary5 (profiles5 i) = starSummary5 := by
  apply QDSInformation.five_summary <;> assumption

theorem local_separation : ∀ (i : Fin 6) (a b : Fin 5),
    localSeparation5 (profiles5 i) a b = if a = b then 0 else 2 := by
  apply QDSInformation.local_separation <;> assumption

theorem five_fiber : ∀ s : Input5,
    summary5 s = starSummary5 ↔ ∃ i : Fin 6, s = profiles5 i := by
  apply QDSInformation.five_fiber <;> assumption

theorem five_score_formula : ∀ (i : Fin 6) (t : Tree5),
    score5 (profiles5 i) t + (if containsTreeQuartet5 (profiles5 i) t then 1 else 0) = 2 := by
  apply QDSInformation.five_score_formula <;> assumption

theorem five_score_bounds : ∀ (i : Fin 6) (t : Tree5),
    1 ≤ score5 (profiles5 i) t ∧ score5 (profiles5 i) t ≤ 2 := by
  apply QDSInformation.five_score_bounds <;> assumption

theorem five_optimum : ∀ i : Fin 6, ∃ t : Tree5, score5 (profiles5 i) t = 2 := by
  apply QDSInformation.five_optimum <;> assumption

theorem five_bad_input : ∀ t : Tree5, ∃ i : Fin 6, score5 (profiles5 i) t = 1 := by
  apply QDSInformation.five_bad_input <;> assumption

theorem five_score_column : ∀ t : Tree5, ∑ i : Fin 6, score5 (profiles5 i) t = 10 := by
  apply QDSInformation.five_score_column <;> assumption

theorem five_score_row : ∀ i : Fin 6, ∑ t : Tree5, score5 (profiles5 i) t = 25 := by
  apply QDSInformation.five_score_row <;> assumption

theorem five_win_column : ∀ t : Tree5, ∑ i : Fin 6, win5 i t = 4 := by
  apply QDSInformation.five_win_column <;> assumption

theorem five_win_row : ∀ i : Fin 6, ∑ t : Tree5, win5 i t = 10 := by
  apply QDSInformation.five_win_row <;> assumption

theorem deterministic_obstruction (decode : Summary5 → Tree5) :
    ∃ i : Fin 6, score5 (profiles5 i) (decode (summary5 (profiles5 i))) = 1 := by
  apply QDSInformation.deterministic_obstruction <;> assumption

theorem expected_score_total {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (choose : Ω → Tree5) (hmass : ∑ ω, w ω = 1) :
    ∑ i : Fin 6, expectedScore5 w choose i = 10 := by
  apply QDSInformation.expected_score_total <;> assumption

theorem expected_win_total {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (choose : Ω → Tree5) (hmass : ∑ ω, w ω = 1) :
    ∑ i : Fin 6, expectedWin5 w choose i = 4 := by
  apply QDSInformation.expected_win_total <;> assumption

theorem randomized_score_bound {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (choose : Ω → Tree5) (hmass : ∑ ω, w ω = 1) :
    ∃ i : Fin 6, expectedScore5 w choose i ≤ (5 : ℝ) / 3 := by
  apply QDSInformation.randomized_score_bound <;> assumption

theorem randomized_win_bound {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (choose : Ω → Tree5) (hmass : ∑ ω, w ω = 1) :
    ∃ i : Fin 6, expectedWin5 w choose i ≤ (2 : ℝ) / 3 := by
  apply QDSInformation.randomized_win_bound <;> assumption

theorem uniform_score_attains (i : Fin 6) :
    expectedScore5 (fun _ : Tree5 => (1 : ℝ) / 15) id i = (5 : ℝ) / 3 := by
  apply QDSInformation.uniform_score_attains <;> assumption

theorem uniform_probability :
    (∀ _t : Tree5, 0 ≤ (1 : ℝ) / 15) ∧
      (∑ _t : Tree5, (1 : ℝ) / 15) = 1 := by
  apply QDSInformation.uniform_probability <;> assumption

theorem uniform_win_attains (i : Fin 6) :
    expectedWin5 (fun _ : Tree5 => (1 : ℝ) / 15) id i = (2 : ℝ) / 3 := by
  apply QDSInformation.uniform_win_attains <;> assumption

theorem block_summary_constant {k : ℕ} (s r : Fin k → Fin 6) :
    blockSummary s = blockSummary r := by
  apply QDSInformation.block_summary_constant <;> assumption

theorem block_distance_constant {k : ℕ} (s r : Fin k → Fin 6) :
    blockDistance s = blockDistance r := by
  apply QDSInformation.block_distance_constant <;> assumption

theorem block_score_bound {k : ℕ} (s : Fin k → Fin 6) (t : Fin k → Tree5) :
    blockScore s t ≤ 2 * k := by
  apply QDSInformation.block_score_bound <;> assumption

theorem block_optimum {k : ℕ} (s : Fin k → Fin 6) :
    ∃ t : Fin k → Tree5, blockScore s t = 2 * k := by
  apply QDSInformation.block_optimum <;> assumption

theorem block_bad_input {k : ℕ} (t : Fin k → Tree5) :
    ∃ s : Fin k → Fin 6, blockScore s t = k := by
  apply QDSInformation.block_bad_input <;> assumption

theorem expected_block_decomposition {k : ℕ} {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (choose : Ω → Fin k → Tree5) (s : Fin k → Fin 6) :
    expectedBlockScore w choose s =
      ∑ b : Fin k, expectedScore5 w (fun ω => choose ω b) (s b) := by
  apply QDSInformation.expected_block_decomposition <;> assumption

theorem randomized_block_bound {k : ℕ} {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (choose : Ω → Fin k → Tree5) (hmass : ∑ ω, w ω = 1) :
    ∃ s : Fin k → Fin 6, expectedBlockScore w choose s ≤ (5 : ℝ) / 3 * k := by
  apply QDSInformation.randomized_block_bound <;> assumption

theorem three_quartet_trade {α : Type*} [DecidableEq α]
    (a b c d e x y : α) :
    rawSummary (tradeLeft a b c d e) x y =
      rawSummary (tradeRight a b c d e) x y := by
  apply QDSInformation.three_quartet_trade <;> assumption

theorem trade_in_common_context {α : Type*} [DecidableEq α]
    (a b c d e x y : α) (Q : List (RawQuartet α)) :
    rawSummary (Q ++ tradeLeft a b c d e) x y =
      rawSummary (Q ++ tradeRight a b c d e) x y := by
  apply QDSInformation.trade_in_common_context <;> assumption

theorem six_summary : summary6 witnessA6 = summary6 witnessB6 := by
  apply QDSInformation.six_summary <;> assumption

theorem six_optima_distinct : optimumA6 ≠ optimumB6 := by
  apply QDSInformation.six_optima_distinct <;> assumption

theorem six_optima_realizable :
    (∃ t : Tree6, signature6 t = optimumA6) ∧
    (∃ t : Tree6, signature6 t = optimumB6) := by
  apply QDSInformation.six_optima_realizable <;> assumption

theorem six_unique_A : ∀ t : Tree6,
    score6 witnessA6 t ≤ 9 ∧ (score6 witnessA6 t = 9 ↔ signature6 t = optimumA6) := by
  apply QDSInformation.six_unique_A <;> assumption

theorem six_unique_B : ∀ t : Tree6,
    score6 witnessB6 t ≤ 9 ∧ (score6 witnessB6 t = 9 ↔ signature6 t = optimumB6) := by
  apply QDSInformation.six_unique_B <;> assumption

theorem six_no_common_optimum : ∀ t : Tree6,
    score6 witnessA6 t ≤ 8 ∨ score6 witnessB6 t ≤ 8 := by
  apply QDSInformation.six_no_common_optimum <;> assumption

theorem six_decoder_obstruction (decode : (Pair6 → ℕ) → Tree6) :
    score6 witnessA6 (decode (summary6 witnessA6)) ≤ 8 ∨
      score6 witnessB6 (decode (summary6 witnessB6)) ≤ 8 := by
  apply QDSInformation.six_decoder_obstruction <;> assumption

theorem six_optimal_lottery :
    ∃ a b : Tree6, score6 witnessA6 a = 9 ∧ score6 witnessB6 a = 8 ∧
      score6 witnessA6 b = 8 ∧ score6 witnessB6 b = 9 := by
  apply QDSInformation.six_optimal_lottery <;> assumption

theorem six_randomized_obstruction {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (decode : (Pair6 → ℕ) → Ω → Tree6)
    (hnonneg : ∀ ω, 0 ≤ w ω) (hmass : ∑ ω, w ω = 1) :
    (∑ ω, w ω * (score6 witnessA6 (decode (summary6 witnessA6) ω) : ℝ)) ≤ 17 / 2 ∨
    (∑ ω, w ω * (score6 witnessB6 (decode (summary6 witnessB6) ω) : ℝ)) ≤ 17 / 2 := by
  apply QDSInformation.six_randomized_obstruction <;> assumption

end QDSInformationChallenge
