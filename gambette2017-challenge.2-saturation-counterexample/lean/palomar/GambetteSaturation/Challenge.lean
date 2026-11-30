import Mathlib

/-! Independent Palomar Challenge: definitions duplicated exactly; only goals are intentionally open. -/


/-!
Finite data for Gambette-Huber-Kelk 2017, saturation necessity.
The source mathematical proof classifies actual level-1 networks;
these finite definitions encode its 24-case and 10-case certificate tables.
Source reviewed, Lean never compiled or kernel checked.
-/

namespace GambetteCertificates

/-- Normalized rooted triplet with a canonical unordered cherry pair. -/
def norm4 (a b c : Fin 4) : Fin 4 × Fin 4 × Fin 4 :=
  if a.val ≤ b.val then (a, b, c) else (b, a, c)

/-- The four selected triplets on core taxa {0,2,3,4}, relabeled to Fin 4. -/
def core4 : Finset (Fin 4 × Fin 4 × Fin 4) :=
  {norm4 0 1 3, norm4 0 3 2, norm4 1 3 0, norm4 2 3 1}

/-- The complete 7-triplet set of the simple 4-leaf gall with
    long-arm leaves a then b, short-arm leaf c, and reticulation leaf h. -/
def gall7 (a b c h : Fin 4) : Finset (Fin 4 × Fin 4 × Fin 4) :=
  {norm4 a b c, norm4 a b h, norm4 b h a, norm4 a h c,
    norm4 c h a, norm4 b h c, norm4 c h b}

/-- Full 5-leaf rooted triplet signature; each integer bit encodes a
    canonical ordered cherry pair and one outgroup. -/
def targetMask : Nat := 1058039863

/-- The selected five-triplet lasso signature. -/
def definingMask : Nat := 553650209

/-- The 10 extensions of the unique simple 4-leaf gall, in edge order:
    (r,u),(r,v),(u,0),(u,w),(v,3),(v,h),(w,2),(w,h),(h,4),new-root.
    The table itself is independently recomputed from graphs in Python. -/
def attachmentMask (i : Fin 10) : Nat :=
  match i.val with
  | 0 => 1058040382
  | 1 => 1057983032
  | 2 => 1058039863
  | 3 => 1058306102
  | 4 => 789547576
  | 5 => 790596152
  | 6 => 1024751670
  | 7 => 1025275958
  | 8 => 756922426
  | _ => 1061161592

/-- Five non-isomorphic competitor networks, recorded with complete arcs in JSON. -/
def competitorMask (i : Fin 5) : Nat :=
  match i.val with
  | 0 => 527460407
  | 1 => 1058040382
  | 2 => 1063280695
  | 3 => 1007708215
  | _ => 1006112263

/-- Target triplets omitted by a given competing level-1 network. -/
def omittedMask (i : Fin 5) : Nat :=
  match i.val with
  | 0 => 536870912
  | 1 => 1
  | 2 => 1050624
  | 3 => 50331648
  | _ => 67133488

end GambetteCertificates

namespace GambetteSaturationSubmission
open GambetteCertificates

theorem four_leaf_unique :
    ∀ a b c h : Fin 4,
      a ≠ b → a ≠ c → a ≠ h → b ≠ c → b ≠ h → c ≠ h →
      core4 ⊆ gall7 a b c h →
      a = 0 ∧ b = 1 ∧ c = 2 ∧ h = 3 := by
  sorry

theorem attachment_unique :
    ∀ i : Fin 10,
      Nat.testBit (attachmentMask i) 0 = true ↔ i.val = 2 := by
  sorry

theorem defining_subset_target :
    Nat.land targetMask definingMask = definingMask := by
  sorry

theorem every_competitor_misses :
    ∀ i : Fin 5, Nat.land (competitorMask i) targetMask ≠ targetMask := by
  sorry

theorem omissions_disjoint :
    ∀ i j : Fin 5, i ≠ j → Nat.land (omittedMask i) (omittedMask j) = 0 := by
  sorry

end GambetteSaturationSubmission
