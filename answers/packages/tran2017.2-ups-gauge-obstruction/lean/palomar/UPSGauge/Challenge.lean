module
public import Mathlib

@[expose] public section

namespace UPSGaugeChallenge

open scoped BigOperators

structure Scoring (α : Type) where
  sub : α → α → ℚ
  left : α → ℚ
  right : α → ℚ

abbrev Column (α : Type) := Option α × Option α

def gauge {α : Type} (s : Scoring α) (c : ℚ) : Scoring α where
  sub x y := s.sub x y + 2 * c
  left x := s.left x + c
  right y := s.right y + c

def colScore {α : Type} (s : Scoring α) : Column α → ℚ
  | (some x, some y) => s.sub x y
  | (some x, none) => s.left x
  | (none, some y) => s.right y
  | (none, none) => 0

def colMass {α : Type} : Column α → ℚ
  | (some _, some _) => 2
  | (some _, none) => 1
  | (none, some _) => 1
  | (none, none) => 0

def score {α : Type} (s : Scoring α) (a : List (Column α)) : ℚ :=
  (a.map (colScore s)).sum

def mass {α : Type} (a : List (Column α)) : ℚ := (a.map colMass).sum

def rowL {α : Type} (a : List (Column α)) : List α := a.filterMap Prod.fst

def rowR {α : Type} (a : List (Column α)) : List α := a.filterMap Prod.snd

def nw {α : Type} (s : Scoring α) : List α → List α → ℚ
  | [], [] => 0
  | x :: xs, [] => s.left x + nw s xs []
  | [], y :: ys => s.right y + nw s [] ys
  | x :: xs, y :: ys =>
      max (s.sub x y + nw s xs ys)
        (max (s.left x + nw s xs (y :: ys))
          (s.right y + nw s (x :: xs) ys))
termination_by xs ys => xs.length + ys.length

def optimum {α : Type} (s : Scoring α) (a : List (Column α)) : ℚ :=
  nw s (rowL a) (rowR a)

def partitionTerms {α : Type} (s : Scoring α) (pre : List (Column α)) :
    List (Column α) → List ℚ
  | [] => []
  | p :: rest =>
      (optimum s pre + optimum s [p] + optimum s rest) ::
        partitionTerms s (pre ++ [p]) rest

def guardedRatio (d q : ℚ) : ℚ := if 0 < q then q / d else 0

def ups {α : Type} (s : Scoring α) (a : List (Column α)) : ℚ :=
  ((partitionTerms s [] a).map (guardedRatio (optimum s a))).sum / a.length

def project {α : Type} (a : List (Column α)) : List (Column α) :=
  a.filter (fun p => p.1.isSome || p.2.isSome)

def regret {α : Type} (s : Scoring α) (a : List (Column α)) : ℚ :=
  optimum s a - score s a

theorem score_le_optimum {α : Type} (s : Scoring α) (a : List (Column α)) :
    score s a ≤ optimum s a := by
  sorry

theorem nw_attained {α : Type} (s : Scoring α) (xs ys : List α) :
    ∃ a : List (Column α), rowL a = xs ∧ rowR a = ys ∧ score s a = nw s xs ys := by
  sorry

theorem score_gauge {α : Type} (s : Scoring α) (c : ℚ) (a : List (Column α)) :
    score (gauge s c) a = score s a + c * mass a := by
  sorry

theorem score_order_gauge {α : Type} (s : Scoring α) (c : ℚ)
    (a b : List (Column α)) (hl : rowL a = rowL b) (hr : rowR a = rowR b) :
    score (gauge s c) a ≤ score (gauge s c) b ↔ score s a ≤ score s b := by
  sorry

theorem nw_gauge {α : Type} (s : Scoring α) (c : ℚ) (xs ys : List α) :
    nw (gauge s c) xs ys = nw s xs ys + c * ((xs.length : ℚ) + ys.length) := by
  sorry

theorem partition_bound {α : Type} (s : Scoring α) (pre rest : List (Column α))
    (p : Column α) :
    optimum s pre + optimum s [p] + optimum s rest ≤ optimum s (pre ++ p :: rest) := by
  sorry

theorem partitionTerms_gauge {α : Type} (s : Scoring α) (c : ℚ)
    (pre a : List (Column α)) :
    partitionTerms (gauge s c) pre a =
      (partitionTerms s pre a).map (fun q => q + c * mass (pre ++ a)) := by
  sorry

theorem nonpositive_branch_skipped {α : Type} (s : Scoring α) (a : List (Column α))
    (hd : optimum s a ≤ 0) (q : ℚ) (hq : q ∈ partitionTerms s [] a) :
    ¬ 0 < q := by
  sorry

theorem ups_nonpositive {α : Type} (s : Scoring α) (a : List (Column α))
    (hd : optimum s a ≤ 0) : ups s a = 0 := by
  sorry

theorem exists_flat_finite_family {α : Type} (s : Scoring α)
    (inputs : List (List α × List α))
    (hn : ∀ p ∈ inputs, 0 < p.1.length + p.2.length) :
    ∃ c : ℚ, ∀ a : List (Column α), (rowL a, rowR a) ∈ inputs →
      ups (gauge s c) a = 0 := by
  sorry

def familyUPS {α : Type} (s : Scoring α) (pairs : List (List (Column α))) : ℚ :=
  (pairs.map (ups s)).sum / pairs.length

theorem family_zero_of_pair_zero {α : Type} (s : Scoring α)
    (pairs : List (List (Column α))) (h : ∀ a ∈ pairs, ups s a = 0) :
    familyUPS s pairs = 0 := by
  sorry

def weightedScore {α ι : Type} [Fintype ι] (s : Scoring α)
    (w : ι → ℚ) (a : ι → List (Column α)) : ℚ := ∑ i, w i * score s (a i)

theorem weighted_order_gauge {α ι : Type} [Fintype ι] (s : Scoring α) (c : ℚ)
    (w : ι → ℚ) (a b : ι → List (Column α))
    (hl : ∀ i, rowL (a i) = rowL (b i)) (hr : ∀ i, rowR (a i) = rowR (b i)) :
    weightedScore (gauge s c) w a ≤ weightedScore (gauge s c) w b ↔
      weightedScore s w a ≤ weightedScore s w b := by
  sorry

theorem regret_nonnegative {α : Type} (s : Scoring α) (a : List (Column α)) :
    0 ≤ regret s a := by
  sorry

theorem regret_zero_iff {α : Type} (s : Scoring α) (a : List (Column α)) :
    regret s a = 0 ↔ score s a = optimum s a := by
  sorry

theorem regret_gauge {α : Type} (s : Scoring α) (c : ℚ) (a : List (Column α)) :
    regret (gauge s c) a = regret s a := by
  sorry

theorem regret_projection {α : Type} (s : Scoring α) (a : List (Column α)) :
    regret s (project a) = regret s a := by
  sorry

theorem regret_order {α : Type} (s : Scoring α) (a b : List (Column α))
    (hl : rowL a = rowL b) (hr : rowR a = rowR b) :
    regret s a ≤ regret s b ↔ score s b ≤ score s a := by
  sorry

def singletonScore {α : Type} (s : Scoring α) (a : List (Column α)) : ℚ :=
  (a.map (fun p => optimum s [p])).sum

def projectedDeficit {α : Type} (s : Scoring α) (a : List (Column α)) : ℚ :=
  let b := project a
  ((partitionTerms s [] b).map (fun q => optimum s b - q)).sum

theorem projectedDeficit_nonnegative {α : Type} (s : Scoring α)
    (a : List (Column α)) : 0 ≤ projectedDeficit s a := by
  sorry

theorem projectedDeficit_bounds {α : Type} (s : Scoring α) (a : List (Column α)) :
    optimum s (project a) - singletonScore s (project a) ≤ projectedDeficit s a ∧
    projectedDeficit s a ≤ (project a).length *
      (optimum s (project a) - singletonScore s (project a)) := by
  sorry

theorem projectedDeficit_regret_bounds {α : Type} (s : Scoring α)
    (h : ∀ x y, s.left x + s.right y ≤ s.sub x y) (a : List (Column α)) :
    regret s a ≤ projectedDeficit s a ∧
      projectedDeficit s a ≤ (project a).length * regret s a := by
  sorry

theorem projectedDeficit_zero_iff {α : Type} (s : Scoring α)
    (h : ∀ x y, s.left x + s.right y ≤ s.sub x y) (a : List (Column α)) :
    projectedDeficit s a = 0 ↔ score s a = optimum s a := by
  sorry

theorem projectedDeficit_certifies_iff {α : Type} (s : Scoring α) :
    (∀ a : List (Column α), projectedDeficit s a = 0 ↔ score s a = optimum s a) ↔
      (∀ x y, s.left x + s.right y ≤ s.sub x y) := by
  sorry

theorem projectedDeficit_gauge {α : Type} (s : Scoring α) (c : ℚ)
    (a : List (Column α)) : projectedDeficit (gauge s c) a = projectedDeficit s a := by
  sorry

theorem projectedDeficit_projection {α : Type} (s : Scoring α)
    (a : List (Column α)) : projectedDeficit s (project a) = projectedDeficit s a := by
  sorry

theorem projectedDeficit_blank_insert {α : Type} (s : Scoring α)
    (a b : List (Column α)) :
    projectedDeficit s (a ++ (none, none) :: b) = projectedDeficit s (a ++ b) := by
  sorry

def unitScores : Scoring Bool where
  sub x y := if x = y then 1 else -1
  left _ := -1
  right _ := -1

def candidateA : List (Column Bool) :=
  [(some true, none), (some true, some true), (some true, some true), (none, some true)]

def candidateB : List (Column Bool) :=
  [(some true, some true), (some true, none), (some true, none),
   (none, some true), (none, some true)]

def cMinus : ℚ := -9 / 20

def cPlus : ℚ := 9 / 20

theorem witness_rows : rowL candidateA = [true, true, true] ∧
    rowR candidateA = [true, true, true] ∧
    rowL candidateB = [true, true, true] ∧ rowR candidateB = [true, true, true] := by
  sorry

theorem witness_base_values : optimum unitScores candidateA = 3 ∧
    score unitScores candidateA = 0 ∧ score unitScores candidateB = -3 ∧
    partitionTerms unitScores [] candidateA = [0, 0, 0, 0] ∧
    partitionTerms unitScores [] candidateB = [3, 0, -3, -3, 0] := by
  sorry

theorem witness_conventional_signs :
    (gauge unitScores cMinus).sub true true = 1/10 ∧
    (gauge unitScores cMinus).sub true false = -19/10 ∧
    (gauge unitScores cMinus).left true = -29/20 ∧
    (gauge unitScores cPlus).sub true true = 19/10 ∧
    (gauge unitScores cPlus).sub true false = -1/10 ∧
    (gauge unitScores cPlus).left true = -11/20 := by
  sorry

theorem witness_positive_optima :
    optimum (gauge unitScores cMinus) candidateA = 3/10 ∧
    optimum (gauge unitScores cPlus) candidateA = 57/10 := by
  sorry

theorem witness_ups_values :
    ups (gauge unitScores cMinus) candidateA = 0 ∧
    ups (gauge unitScores cMinus) candidateB = 1/5 ∧
    ups (gauge unitScores cPlus) candidateA = 9/19 ∧
    ups (gauge unitScores cPlus) candidateB = 37/95 := by
  sorry

theorem strict_gauge_reversal :
    ups (gauge unitScores cMinus) candidateA < ups (gauge unitScores cMinus) candidateB ∧
    ups (gauge unitScores cPlus) candidateB < ups (gauge unitScores cPlus) candidateA := by
  sorry

theorem witness_true_gap (c : ℚ) :
    score (gauge unitScores c) candidateA - score (gauge unitScores c) candidateB = 3 := by
  sorry

theorem witness_true_preference (c : ℚ) :
    score (gauge unitScores c) candidateB < score (gauge unitScores c) candidateA := by
  sorry

theorem witness_repaired_values (c : ℚ) :
    projectedDeficit (gauge unitScores c) candidateA = 12 ∧
    projectedDeficit (gauge unitScores c) candidateB = 18 := by
  sorry

theorem witness_padding_changes_ups :
    ups (gauge unitScores cPlus) (candidateA ++ [(none, none)]) = 11/19 ∧
    ups (gauge unitScores cPlus) candidateA = 9/19 := by
  sorry

def msaWord {α : Type} {n : ℕ} (a : List (Fin n → Option α)) (i : Fin n) : List α :=
  a.filterMap (fun p => p i)

def msaPairs (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap (fun i =>
    (List.finRange n).filterMap (fun j => if i < j then some (i, j) else none))

def pairColumns {α : Type} {n : ℕ} (a : List (Fin n → Option α))
    (ij : Fin n × Fin n) : List (Column α) := a.map (fun p => (p ij.1, p ij.2))

def msaUPS {α : Type} {n : ℕ} (s : Scoring α) (a : List (Fin n → Option α)) : ℚ :=
  familyUPS s ((msaPairs n).map (pairColumns a))

def msaSP {α : Type} {n : ℕ} (s : Scoring α) (a : List (Fin n → Option α)) : ℚ :=
  ((msaPairs n).map (fun ij => score s (pairColumns a ij))).sum

def liftThree (a : List (Column Bool)) : List (Fin 3 → Option Bool) :=
  a.map (fun p i => if i.val = 0 then p.1 else p.2)

theorem witness_msa_valid :
    (∀ i : Fin 3, msaWord (liftThree candidateA) i = [true, true, true]) ∧
    (∀ i : Fin 3, msaWord (liftThree candidateB) i = [true, true, true]) ∧
    (∀ p ∈ liftThree candidateA, ∃ i : Fin 3, p i ≠ none) ∧
    (∀ p ∈ liftThree candidateB, ∃ i : Fin 3, p i ≠ none) := by
  sorry

theorem witness_msa_ups_values :
    msaUPS (gauge unitScores cMinus) (liftThree candidateA) = 1/3 ∧
    msaUPS (gauge unitScores cMinus) (liftThree candidateB) = 7/15 ∧
    msaUPS (gauge unitScores cPlus) (liftThree candidateA) = 37/57 ∧
    msaUPS (gauge unitScores cPlus) (liftThree candidateB) = 169/285 := by
  sorry

theorem witness_msa_strict_reversal :
    msaUPS (gauge unitScores cMinus) (liftThree candidateA) <
      msaUPS (gauge unitScores cMinus) (liftThree candidateB) ∧
    msaUPS (gauge unitScores cPlus) (liftThree candidateB) <
      msaUPS (gauge unitScores cPlus) (liftThree candidateA) := by
  sorry

theorem witness_msa_true_gap (c : ℚ) :
    msaSP (gauge unitScores c) (liftThree candidateA) -
      msaSP (gauge unitScores c) (liftThree candidateB) = 6 := by
  sorry

def replicateRows {n : ℕ} (f : Fin n → Bool) (a : List (Column Bool)) :
    List (Fin n → Option Bool) :=
  a.map (fun p i => if f i then p.1 else p.2)

def mixedPairs {n : ℕ} (f : Fin n → Bool) : List (Fin n × Fin n) :=
  (msaPairs n).filter (fun ij => f ij.1 != f ij.2)

theorem replicated_valid {n : ℕ} (f : Fin n → Bool)
    (ht : ∃ i, f i = true) (hf : ∃ i, f i = false) :
    (∀ i, msaWord (replicateRows f candidateA) i = [true, true, true]) ∧
    (∀ i, msaWord (replicateRows f candidateB) i = [true, true, true]) ∧
    (∀ p ∈ replicateRows f candidateA, ∃ i, p i ≠ none) ∧
    (∀ p ∈ replicateRows f candidateB, ∃ i, p i ≠ none) := by
  sorry

theorem mixed_pos {n : ℕ} (f : Fin n → Bool)
    (ht : ∃ i, f i = true) (hf : ∃ i, f i = false) :
    0 < (mixedPairs f).length ∧ 0 < (msaPairs n).length := by
  sorry

def choosePair (u v : Bool) (a : List (Column Bool)) : List (Column Bool) :=
  a.map (fun p => (if u then p.1 else p.2, if v then p.1 else p.2))

theorem replicated_values {n : ℕ} (f : Fin n → Bool) (c : ℚ) :
    msaUPS (gauge unitScores cMinus) (replicateRows f candidateA) -
      msaUPS (gauge unitScores cMinus) (replicateRows f candidateB) =
      (mixedPairs f).length * (-1/5 : ℚ) / (msaPairs n).length ∧
    msaUPS (gauge unitScores cPlus) (replicateRows f candidateA) -
      msaUPS (gauge unitScores cPlus) (replicateRows f candidateB) =
      (mixedPairs f).length * (8/95 : ℚ) / (msaPairs n).length ∧
    msaSP (gauge unitScores c) (replicateRows f candidateA) -
      msaSP (gauge unitScores c) (replicateRows f candidateB) =
      (mixedPairs f).length * (3 : ℚ) := by
  sorry

theorem replicated_reversal {n : ℕ} (f : Fin n → Bool)
    (ht : ∃ i, f i = true) (hf : ∃ i, f i = false) (c : ℚ) :
    msaUPS (gauge unitScores cMinus) (replicateRows f candidateA) <
      msaUPS (gauge unitScores cMinus) (replicateRows f candidateB) ∧
    msaUPS (gauge unitScores cPlus) (replicateRows f candidateB) <
      msaUPS (gauge unitScores cPlus) (replicateRows f candidateA) ∧
    msaSP (gauge unitScores c) (replicateRows f candidateB) <
      msaSP (gauge unitScores c) (replicateRows f candidateA) := by
  sorry

def msaDeficit {α : Type} {n : ℕ} (s : Scoring α) (a : List (Fin n → Option α)) : ℚ :=
  ((msaPairs n).map (fun ij => projectedDeficit s (pairColumns a ij))).sum

theorem replicated_deficit {n : ℕ} (f : Fin n → Bool) (c : ℚ) :
    msaDeficit (gauge unitScores c) (replicateRows f candidateA) -
      msaDeficit (gauge unitScores c) (replicateRows f candidateB) =
      (mixedPairs f).length * (-6 : ℚ) := by
  sorry

end UPSGaugeChallenge
