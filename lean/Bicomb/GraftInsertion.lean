module

public import Bicomb.Graft
public import Bicomb.PdaGraft

@[expose] public noncomputable section

namespace Bicomb

variable {a b c s v : Labels} {t u g : Hierarchy}

/-- Attachment above the root places the survivor tree and the graft on opposite sides. -/
theorem rootProduct_graft_root (ht : Binary s t) (hg : Binary c g) (hd : Disjoint s c) :
    rootProduct (s ∪ c) (graft t c s g) = (s.card : ℝ) * c.card := by
  rw [graft_root ht, rootProduct_fork ht hg hd]

/-- Attachment in the left subtree enlarges just its side of the root split. -/
theorem rootProduct_graft_left (ht : Binary a t) (hu : Binary b u) (hd : Disjoint a b)
    (hg : Binary c g) (hc : Disjoint (a ∪ b) c) (hv : v ∈ t) :
    rootProduct ((a ∪ b) ∪ c) (graft (fork a b t u) c v g) =
      ((a.card : ℝ) + c.card) * b.card := by
  obtain ⟨hac, hbc⟩ := Finset.disjoint_union_left.mp hc
  have hd' : Disjoint (a ∪ c) b := Finset.disjoint_union_left.mpr ⟨hd, hbc.symm⟩
  rw [graft_left ht hu hd hv, Finset.union_right_comm a b c,
    rootProduct_fork (binary_graft ht hg hac hv) hu hd',
    Finset.card_union_of_disjoint hac, Nat.cast_add]

/-- Attachment in the right subtree enlarges just its side of the root split. -/
theorem rootProduct_graft_right (ht : Binary a t) (hu : Binary b u) (hd : Disjoint a b)
    (hg : Binary c g) (hc : Disjoint (a ∪ b) c) (hv : v ∈ u) :
    rootProduct ((a ∪ b) ∪ c) (graft (fork a b t u) c v g) =
      (a.card : ℝ) * (b.card + (c.card : ℝ)) := by
  obtain ⟨hac, hbc⟩ := Finset.disjoint_union_left.mp hc
  have hd' : Disjoint a (b ∪ c) := Finset.disjoint_union_right.mpr ⟨hd, hac⟩
  rw [graft_right ht hu hd hv, Finset.union_assoc a b c,
    rootProduct_fork ht (binary_graft hu hg hbc hv) hd',
    Finset.card_union_of_disjoint hbc, Nat.cast_add]

end Bicomb
