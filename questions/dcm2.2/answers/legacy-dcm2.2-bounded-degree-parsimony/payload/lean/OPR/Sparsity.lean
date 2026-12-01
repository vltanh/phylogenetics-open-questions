import OPR.Bounds

namespace OPR

private theorem cherry_pair_count (v : α) (c : Clause α) (bit : Bool) :
    (((skeletonCherry v false).leaves.map (character c)).count bit +
      ((skeletonCherry v true).leaves.map (character c)).count bit) = 2 := by
  cases hc : c v with
  | none => cases bit <;> simp [skeletonCherry, Skeleton.leaves, character, hc]
  | some polarity =>
    cases polarity <;> cases bit <;>
      simp [skeletonCherry, Skeleton.leaves, character, hc]

private theorem comb_character_count (vars : List α) (c : Clause α) (bit : Bool) :
    (((skeletonComb vars).leaves.map (character c)).count bit) =
      2 * vars.length + if bit then 1 else 0 := by
  induction vars with
  | nil => cases bit <;> rfl
  | cons v vs ih =>
    change ((((skeletonCherry v false).leaves ++ (skeletonCherry v true).leaves ++
      (skeletonComb vs).leaves).map (character c)).count bit) = _
    simp only [List.map_append, List.count_append]
    rw [cherry_pair_count, ih]
    simp only [List.length_cons, Nat.mul_add, Nat.mul_one]
    omega

/-- Every character has equally many zeros and ones, whatever its clause length. -/
theorem balanced_character (vars : List α) (c : Clause α) (bit : Bool) :
    (((skeleton vars).leaves.map (character c)).count bit) = 2 * vars.length + 1 := by
  change (([Taxon.left] ++ (skeletonComb vars).leaves).map (character c)).count bit = _
  simp only [List.map_append, List.count_append]
  rw [comb_character_count]
  cases bit <;> simp [character, Nat.add_comm]

/-- The common reference character uses mixed cherries at every variable. -/
def background : Taxon α → Bool := character (fun _ => none)

def difference (c : Clause α) (a : Taxon α) : Bool :=
  character c a != background a

def characterDistance (vars : List α) (c : Clause α) : Nat :=
  ((skeleton vars).leaves.filter (difference c)).length

private theorem cherry_pair_distance (v : α) (c : Clause α) :
    ((skeletonCherry v false).leaves.filter (difference c)).length +
      ((skeletonCherry v true).leaves.filter (difference c)).length =
      if (c v).isSome then 2 else 0 := by
  cases hc : c v with
  | none => simp [skeletonCherry, Skeleton.leaves, difference, character, background, hc]
  | some polarity =>
    cases polarity <;>
      simp [skeletonCherry, Skeleton.leaves, difference, character, background, hc]

private theorem comb_character_distance (vars : List α) (c : Clause α) :
    ((skeletonComb vars).leaves.filter (difference c)).length = 2 * clauseSize vars c := by
  induction vars with
  | nil => simp [skeletonComb, Skeleton.leaves, difference, character, background, clauseSize]
  | cons v vs ih =>
    change (((skeletonCherry v false).leaves ++ (skeletonCherry v true).leaves ++
      (skeletonComb vs).leaves).filter (difference c)).length = _
    simp only [List.filter_append, List.length_append]
    rw [cherry_pair_distance, ih]
    cases hc : c v <;>
      simp [clauseSize, hc, Nat.mul_add, Nat.add_comm]

/-- Each present variable changes exactly two entries from the fixed background. -/
theorem character_distance_formula (vars : List α) (c : Clause α) :
    characterDistance vars c = 2 * clauseSize vars c := by
  change (([Taxon.left] ++ (skeletonComb vars).leaves).filter (difference c)).length = _
  simp only [List.filter_append, List.length_append]
  rw [comb_character_distance]
  simp [difference, character, background]

/-- Three-literal clauses give characters in one Hamming ball of radius six. -/
theorem three_literal_distance (vars : List α) (c : Clause α)
    (h : clauseSize vars c ≤ 3) : characterDistance vars c ≤ 6 := by
  rw [character_distance_formula]
  omega

end OPR
