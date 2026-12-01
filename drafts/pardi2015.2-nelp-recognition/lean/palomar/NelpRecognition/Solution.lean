module
public import NelpRecognition.Main
public import NelpRecognition.Defs
import all NelpRecognition.Defs
@[expose] public section

namespace NelpRecognitionChallenge
open NelpRecognition
open scoped BigOperators

theorem vertex_count (n : ℕ) : Fintype.card (Vertex n) = 2 * n + 3 := by
  exact NelpRecognition.vertex_count n

theorem spine_has_two_children {n : ℕ} (i : Fin (n + 1)) :
    (children (.inl i : Vertex n)).card = 2 := by
  exact NelpRecognition.spine_has_two_children i

theorem leaf_has_no_children {n : ℕ} (i : Fin (n + 2)) :
    children (.inr i : Vertex n) = ∅ := by
  exact NelpRecognition.leaf_has_no_children i

theorem child_rank_increases {n : ℕ} {u v : Vertex n} (h : v ∈ children u) :
    rank u < rank v := by
  exact NelpRecognition.child_rank_increases h

theorem parent_none_iff_root {n : ℕ} (v : Vertex n) :
    parent v = none ↔ v = root n := by
  exact NelpRecognition.parent_none_iff_root v

theorem children_iff_parent {n : ℕ} (u v : Vertex n) :
    v ∈ children u ↔ parent v = some u := by
  exact NelpRecognition.children_iff_parent u v

theorem terminal_path_length {n : ℕ} (a : Fin n → ℕ) (s : Finset (Fin n)) :
    pathLength a (terminalPath s) = n + 1 + subsetWeight a s := by
  exact NelpRecognition.terminal_path_length a s

theorem nelp_iff_subsetWeight_injective {n : ℕ} (a : Fin n → ℕ) :
    NELP a ↔ Function.Injective (subsetWeight a) := by
  exact NelpRecognition.nelp_iff_subsetWeight_injective a

theorem not_nelp_iff_subsetCollision {n : ℕ} (a : Fin n → ℕ) :
    ¬NELP a ↔ SubsetCollision a := by
  exact NelpRecognition.not_nelp_iff_subsetCollision a

theorem collision_iff_equalSubsetSum {n : ℕ} (a : Fin n → ℕ)
    (ha : ∀ i, 0 < a i) : SubsetCollision a ↔ EqualSubsetSum a := by
  exact NelpRecognition.collision_iff_equalSubsetSum a ha

theorem not_nelp_iff_equalSubsetSum {n : ℕ} (a : Fin n → ℕ)
    (ha : ∀ i, 0 < a i) : ¬NELP a ↔ EqualSubsetSum a := by
  exact NelpRecognition.not_nelp_iff_equalSubsetSum a ha

theorem nelp_total_increment_bound {n : ℕ} (a : Fin n → ℕ) (h : NELP a) :
    2 ^ n ≤ (∑ i, a i) + 1 := by
  exact NelpRecognition.nelp_total_increment_bound a h

theorem root_only_iff {α : Type*} (E : α → α → ℕ → Prop) (r : α)
    (hr : RootReachable E r) : WalkNELP E ↔ RootWalkNELP E r := by
  exact NelpRecognition.root_only_iff E r hr

theorem histogram_recurrence (ins : Incoming) (fuel v d : ℕ) :
    histogram (pathWeights ins (fuel + 1) v) d = baseCount v d +
      contributions (fun u t => histogram (pathWeights ins fuel u) t) (ins v) d := by
  exact NelpRecognition.histogram_recurrence ins fuel v d

theorem cappedCount_correct (ins : Incoming) (fuel v d : ℕ) :
    cappedCount ins fuel v d = cap (histogram (pathWeights ins fuel v) d) := by
  exact NelpRecognition.cappedCount_correct ins fuel v d

theorem collision_test_correct (ins : Incoming) (fuel v d : ℕ) :
    cappedCount ins fuel v d = 2 ↔ 2 ≤ histogram (pathWeights ins fuel v) d := by
  exact NelpRecognition.collision_test_correct ins fuel v d

theorem pathWeights_complete (ins : Incoming) (h : Ordered ins) (fuel v : ℕ)
    (hv : v ≤ fuel) : pathWeights ins fuel v = pathWeights ins v v := by
  exact NelpRecognition.pathWeights_complete ins h fuel v hv

theorem pathWeights_length_bound (ins : Incoming) (W : ℕ)
    (hw : ∀ v e, e ∈ ins v → e.2 ≤ W) (fuel v d : ℕ)
    (hd : d ∈ pathWeights ins fuel v) : d ≤ fuel * W := by
  exact NelpRecognition.pathWeights_length_bound ins W hw fuel v d hd

end NelpRecognitionChallenge
