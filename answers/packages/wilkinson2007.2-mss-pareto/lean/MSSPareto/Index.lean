import MSSPareto.Defs

namespace MSSPareto
open scoped BigOperators

/-- A search index for the retained split families. The leaf check certifies
membership even if a generated pivot points to the wrong branch. -/
inductive FamilyIndex where
  | rows : List Family → FamilyIndex
  | branch : Nat → FamilyIndex → FamilyIndex → FamilyIndex

def familyCode (H : Family) : Nat := ∑ s ∈ H, 2 ^ s.val

def FamilyIndex.chunks : FamilyIndex → List (List Family)
  | .rows entries => [entries]
  | .branch _ left right => left.chunks ++ right.chunks

def FamilyIndex.containsAt (code : Nat) (H : Family) : FamilyIndex → Bool
  | .rows entries => decide (H ∈ entries)
  | .branch pivot left right =>
    if code < pivot then left.containsAt code H else right.containsAt code H

def FamilyIndex.contains (index : FamilyIndex) (H : Family) : Bool :=
  index.containsAt (familyCode H) H

theorem FamilyIndex.mem_of_containsAt (index : FamilyIndex) (code : Nat) (H : Family)
    (h : index.containsAt code H = true) : H ∈ index.chunks.flatten := by
  induction index with
  | rows entries => simpa [containsAt, chunks] using h
  | branch pivot left right ihLeft ihRight =>
    by_cases hp : code < pivot
    · have hleft := ihLeft (by simpa [containsAt, hp] using h)
      simpa [chunks] using List.mem_append_left (right.chunks.flatten) hleft
    · have hright := ihRight (by simpa [containsAt, hp] using h)
      simpa [chunks] using List.mem_append_right (left.chunks.flatten) hright

def FamilyIndex.allRows (p : Family → Bool) : FamilyIndex → Bool
  | .rows entries => entries.all p
  | .branch _ left right => left.allRows p && right.allRows p

theorem FamilyIndex.allRows_branch (p : Family → Bool) (pivot : Nat)
    (left right : FamilyIndex) (hl : left.allRows p = true) (hr : right.allRows p = true) :
    (.branch pivot left right : FamilyIndex).allRows p = true := by
  simp [allRows, hl, hr]

theorem FamilyIndex.of_allRows (index : FamilyIndex) (p : Family → Bool)
    (h : index.allRows p = true) {H : Family} (hH : H ∈ index.chunks.flatten) : p H = true := by
  induction index with
  | rows entries =>
    exact List.all_eq_true.mp h H (by simpa [chunks] using hH)
  | branch pivot left right ihLeft ihRight =>
    rw [allRows, Bool.and_eq_true] at h
    simp only [chunks, List.flatten_append, List.mem_append] at hH
    rcases hH with hleft | hright
    · exact ihLeft h.1 hleft
    · exact ihRight h.2 hright

end MSSPareto
