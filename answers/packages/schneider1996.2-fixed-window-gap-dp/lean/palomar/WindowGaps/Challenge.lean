module

public import WindowGaps.Defs

public section

namespace WindowGapsChallenge

open scoped BigOperators

noncomputable section

theorem mask_gap_count {α : Type*} (row : List (Option α)) (word : List α)
    (recover : row.filterMap id = word) :
    (row.filter (fun entry => entry.isNone)).length = row.length - word.length := by
  sorry

theorem rowDP_optimum (gap : ℕ → Option ℝ) (base : ℕ → ℕ → ℝ) (u v : ℕ) :
    minimumOf (fun path : List Bool => path.length = u + v ∧ path.count true = u)
      (fun path => maskCost gap base path 0 0) (rowDP gap base u v) := by
  sorry

theorem forward_partition (gap : ℕ → ℝ) (base : ℕ → ℕ → ℝ) (u v : ℕ) :
    forward gap base u v =
      ((masks u v).map (fun path => pathWeight gap base path 0 0)).sum := by
  sorry

theorem prescribed_gap_path_weight (gap : ℕ → ℝ) (base : ℕ → ℕ → ℝ)
    (front back : List Bool) :
    pathWeight gap base (front ++ false :: back) 0 0 =
      pathWeight gap base front 0 0 * gap (front.length + 1) *
        pathWeight gap base back (front.length + 1) (front.count true) := by
  sorry

theorem blockDP_optimum {α : Type*} {h : ℕ} (model : BlockModel α h) (width : ℕ) :
    minimumOf
      (fun path : List (Fin h → Bool) =>
        path.length = width ∧
          blockUsed path (fun _ => 0) = (fun i => (model.words i).length))
      (fun path => blockPathCost model path 0 (fun _ => 0))
      (blockDP model width (fun i => (model.words i).length)) := by
  sorry

theorem entropy_factor_exact {α : Type*} [Fintype α] (c : α → ℕ) (scale : ℕ)
    (positive : 0 < (∑ a, c a)) (divides : (∑ a, c a) ∣ scale) :
    Real.rpow 2 ((scale : ℝ) * baseEntropy c) =
      ((∑ a, (c a : ℝ)) ^ scale) /
        (∏ a, (c a : ℝ) ^ (c a * (scale / (∑ b, c b)))) := by
  sorry

theorem entropy_zero_iff_unanimous {α : Type*} [Fintype α] [DecidableEq α]
    {r : ℕ} (cols : List (Column α r)) :
    windowEntropy cols = 0 ↔ ∀ col ∈ cols, pureColumn col := by
  sorry

theorem zero_entropy_gives_supersequence {α : Type*} [Fintype α] [DecidableEq α]
    {r : ℕ} (words : Fin r → List α) (width : ℕ) (allowEmpty : Bool)
    (cols : List (Column α r)) (hAligned : windowAlignment words width allowEmpty cols)
    (hEntropy : windowEntropy cols + rowPenalty words width = rowPenalty words width) :
    supersequence words width := by
  sorry

theorem singleton_trap_feasible : windowAlignment trapWords 3 false trapAlignment := by
  sorry

theorem singleton_trap_pair_improves :
    0 < windowEntropy trapAlignment ∧
    ∃ cols, windowAlignment trapWords 3 false cols ∧
      cols.map (fun col => col (2 : Fin 3)) =
        trapAlignment.map (fun col => col (2 : Fin 3)) ∧ windowEntropy cols = 0 := by
  sorry

end

end WindowGapsChallenge
