import OPR.Structural

namespace OPR
namespace Skeleton

def leaves : Skeleton α → List α
  | .leaf a => [a]
  | .fork l r => l.leaves ++ r.leaves
  | .triple p q t => p.leaves ++ q.leaves ++ t.leaves

/-- Vertex degrees in the underlying rooted tree, including the parent edge
when `parent=true`. -/
def degrees (parent : Bool) : Skeleton α → List Nat
  | .leaf _ => [if parent then 1 else 0]
  | .fork l r => (if parent then 3 else 2) :: (degrees true l ++ degrees true r)
  | .triple p q t => (if parent then 4 else 3) ::
      (degrees true p ++ degrees true q ++ degrees true t)

end Skeleton

/-- Degrees after suppressing the artificial binary root between the left
endpoint and the comb. Its removal changes neither remaining vertex degree. -/
def unrootedDegrees (vars : List α) : List Nat :=
  1 :: (skeletonComb vars).degrees true

theorem skeletonComb_leaf_length (vars : List α) :
    (skeletonComb vars).leaves.length = 4 * vars.length + 1 := by
  induction vars with
  | nil => rfl
  | cons v vs ih =>
    simp only [skeletonComb, skeletonCherry, Skeleton.leaves, List.length_append,
      List.length_cons, List.length_nil] at *
    omega

theorem skeleton_leaf_length (vars : List α) :
    (skeleton vars).leaves.length = 4 * vars.length + 2 := by
  simp only [skeleton, Skeleton.leaves, List.length_append, List.length_cons,
    List.length_nil, skeletonComb_leaf_length]
  omega

theorem skeletonComb_no_left (vars : List α) :
    Taxon.left ∉ (skeletonComb vars).leaves := by
  induction vars with
  | nil => simp [skeletonComb, Skeleton.leaves]
  | cons v vs ih => simp [skeletonComb, skeletonCherry, Skeleton.leaves, ih]

theorem skeletonComb_cherry_mem (vars : List α) (v : α) (side copy : Bool) :
    Taxon.cherry v side copy ∈ (skeletonComb vars).leaves ↔ v ∈ vars := by
  induction vars with
  | nil => simp [skeletonComb, Skeleton.leaves]
  | cons w vs ih =>
    cases side <;> cases copy <;>
      simp [skeletonComb, skeletonCherry, Skeleton.leaves, ih]

theorem skeletonComb_nodup (vars : List α) (hn : vars.Nodup) :
    (skeletonComb vars).leaves.Nodup := by
  induction vars with
  | nil => simp [skeletonComb, Skeleton.leaves]
  | cons v vs ih =>
    simp only [List.nodup_cons] at hn
    have htail := ih hn.2
    simp [skeletonComb, skeletonCherry, Skeleton.leaves, List.nodup_cons,
      skeletonComb_cherry_mem, hn.1, htail]

/-- Every constructed taxon appears exactly once. -/
theorem skeleton_leaves_nodup (vars : List α) (hn : vars.Nodup) :
    (skeleton vars).leaves.Nodup := by
  simpa [skeleton, Skeleton.leaves, List.nodup_cons, skeletonComb_no_left] using
    skeletonComb_nodup vars hn

theorem comb_degrees_le_four (vars : List α) :
    ∀ d ∈ (skeletonComb vars).degrees true, d ≤ 4 := by
  induction vars with
  | nil => simp [skeletonComb, Skeleton.degrees]
  | cons v vs ih => simpa [skeletonComb, skeletonCherry, Skeleton.degrees] using ih

/-- The degree bound is independent of the number of variables and clauses. -/
theorem maximum_degree_four (vars : List α) :
    ∀ d ∈ unrootedDegrees vars, d ≤ 4 := by
  simpa [unrootedDegrees] using comb_degrees_le_four vars

theorem comb_degree_four_count (vars : List α) :
    ((skeletonComb vars).degrees true).count 4 = vars.length := by
  induction vars with
  | nil => rfl
  | cons v vs ih => simp [skeletonComb, skeletonCherry, Skeleton.degrees, ih]

/-- There is exactly one degree-four vertex for each variable. -/
theorem degree_four_count (vars : List α) :
    (unrootedDegrees vars).count 4 = vars.length := by
  simpa [unrootedDegrees] using comb_degree_four_count vars

theorem comb_vertex_count (vars : List α) :
    ((skeletonComb vars).degrees true).length = 7 * vars.length + 1 := by
  induction vars with
  | nil => rfl
  | cons v vs ih =>
    simp only [skeletonComb, skeletonCherry, Skeleton.degrees, ↓reduceIte,
      List.length_append, List.length_cons, List.length_nil] at *
    omega

/-- The input has linear size: 7n+2 vertices after suppressing the root. -/
theorem input_vertex_count (vars : List α) :
    (unrootedDegrees vars).length = 7 * vars.length + 2 := by
  simp only [unrootedDegrees, List.length_cons, comb_vertex_count]

theorem tree_leaf_length (vars : List α) (ρ : α → Mode) :
    (tree vars ρ).leaves.length = 4 * vars.length + 2 := by
  have hcomb : (comb vars ρ).leaves.length = 4 * vars.length + 1 := by
    induction vars with
    | nil => rfl
    | cons v vs ih =>
      cases hm : ρ v <;>
        simp only [comb, hm, resolve, cherry, BTree.leaves, List.length_append,
          List.length_cons, List.length_nil] at * <;> omega
  simp only [tree, BTree.leaves, List.length_append, List.length_cons,
    List.length_nil, hcomb]
  omega


/-- The number of distinct variables listed in a clause. -/
def clauseSize (vars : List α) (c : Clause α) : Nat :=
  (vars.filter (fun v => (c v).isSome)).length

theorem baseCost_add_clauseSize (vars : List α) (c : Clause α) :
    baseCost vars c + clauseSize vars c = 2 * vars.length := by
  induction vars with
  | nil => rfl
  | cons v vs ih =>
    cases hc : c v <;>
      simp only [baseCost, clauseSize, List.map_cons, List.sum_cons, List.filter_cons,
        hc, Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte,
        List.length_cons] at * <;> omega

theorem baseCost_formula (vars : List α) (c : Clause α) :
    baseCost vars c = 2 * vars.length - clauseSize vars c := by
  have h := baseCost_add_clauseSize vars c
  omega

/-- Explicit output matrix: one binary character row per clause. -/
def outputMatrix (vars : List α) (cs : List (Clause α)) : List (List Bool) :=
  cs.map (fun c => (skeleton vars).leaves.map (character c))

theorem output_matrix_rows (vars : List α) (cs : List (Clause α)) :
    (outputMatrix vars cs).length = cs.length := by
  simp [outputMatrix]

theorem output_matrix_columns (vars : List α) (cs : List (Clause α))
    (row : List Bool) (h : row ∈ outputMatrix vars cs) :
    row.length = 4 * vars.length + 2 := by
  simp only [outputMatrix, List.mem_map] at h
  obtain ⟨c, hc, rfl⟩ := h
  simpa only [List.length_map] using skeleton_leaf_length vars

theorem output_matrix_entries (vars : List α) (cs : List (Clause α)) :
    ((outputMatrix vars cs).map List.length).sum =
      cs.length * (4 * vars.length + 2) := by
  induction cs with
  | nil => simp [outputMatrix]
  | cons c cs ih =>
    simp only [outputMatrix, List.map_cons, List.sum_cons, List.length_map,
      skeleton_leaf_length, List.length_cons] at *
    rw [ih, Nat.add_mul, Nat.one_mul]
    omega

end OPR
