module

public import UnrootedMDC.Main
public import UnrootedMDC.Merge

@[expose] public section

open UnrootedMDC
open UnrootedMDC.Tree
open UnrootedMDC.Segment

namespace UnrootedMDCChallenge

variable {α : Type}

/-- Theorem 1: explicit forwarding to the checked proof. -/
theorem minimum_cover_hull (p : α → Bool) (a b : Tree α)
    (hp : hits p a || hits p b = true)
    (hn : hits (compl p) a || hits (compl p) b = true) :
    ∃ g ∈ rootings a b,
      cover p g + 2 * (markedCount p a + markedCount p b) = edgeHull p a b + 3 ∧
      ∀ g' ∈ rootings a b, cover p g ≤ cover p g' := by
  exact UnrootedMDC.Tree.minimum_cover_hull p a b hp hn

/-- Theorem 2: explicit forwarding to the checked proof. -/
theorem literal_reconciliation_hull_minimum [DecidableEq α] (a b s t : Tree α)
    (hdis : ∀ x, x ∈ s.leaves → x ∉ t.leaves)
    (hsame : SameTaxa (.fork a b) (.fork s t)) :
    ∃ g ∈ rootings a b,
      extraScore g (.fork s t) = hullScore a b (.fork s t) ∧
      ∀ g' ∈ rootings a b, extraScore g (.fork s t) ≤ extraScore g' (.fork s t) := by
  exact UnrootedMDC.Tree.literal_reconciliation_hull_minimum a b s t hdis hsame

/-- Theorem 3: explicit forwarding to the checked proof. -/
theorem joint_optimum_by_hull_scores [DecidableEq α] (a b s t : Tree α)
    (hwell : WellFormed (.fork s t)) (hsame : SameTaxa (.fork a b) (.fork s t)) :
    ∃ g ∈ rootings a b,
      extraScore g (bestSpeciesRoot a b s t) = hullScore a b (bestSpeciesRoot a b s t) ∧
      ∀ s' ∈ rootings s t, ∀ g' ∈ rootings a b,
        extraScore g (bestSpeciesRoot a b s t) ≤ extraScore g' s' := by
  exact UnrootedMDC.Tree.joint_optimum_by_hull_scores a b s t hwell hsame

/-- Theorem 4: explicit forwarding to the checked proof. -/
theorem edgeScore_root_rotation [DecidableEq α] (a b s t u : Tree α) :
    edgeScore a b (.fork (.fork s t) u) + (frontier (cladeColor (.fork t u)) a b - 1) =
      edgeScore a b (.fork s (.fork t u)) + (frontier (cladeColor (.fork s t)) a b - 1) := by
  exact UnrootedMDC.Tree.edgeScore_root_rotation a b s t u

/-- Theorem 5: explicit forwarding to the checked proof. -/
theorem merge_contains {h : Nat} (a b : Segment h) (i : Address h) :
    contains (merge a b) i = (contains a i || contains b i) := by
  exact UnrootedMDC.Segment.merge_contains a b i

/-- Theorem 6: explicit forwarding to the checked proof. -/
theorem merge_amortized {h : Nat} (a b : Segment h) :
    mergeCalls a b + 2 * nodes (merge a b) ≤ 2 * (nodes a + nodes b) + 1 := by
  exact UnrootedMDC.Segment.merge_amortized a b

/-- Theorem 7: explicit forwarding to the checked proof. -/
theorem singleton_build_bound {α : Type} (h : Nat) (f : α → Address h) (t : Tree α) :
    buildCalls (fun x => singleton h (f x)) t + 1 ≤
      2 * (t.leaves.length * (h + 1)) + t.leaves.length := by
  exact UnrootedMDC.Segment.singleton_build_bound h f t

end UnrootedMDCChallenge
