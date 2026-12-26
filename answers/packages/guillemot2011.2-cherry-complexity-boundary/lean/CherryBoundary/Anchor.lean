module

public import CherryBoundary.Tree

@[expose] public section

namespace CherryBoundary

open Finset BTree
open scoped BigOperators

variable {α : Type} [Fintype α] [DecidableEq α]

noncomputable def occurrence (t : BTree (Option α)) (hc : t.Covers) (a : Option α) :
    t.Leaf := Classical.choose ((BTree.mult_pos_iff t a).mp (hc a))

theorem occurrence_label (t : BTree (Option α)) (hc : t.Covers) (a : Option α) :
    t.label (occurrence t hc a) = a :=
  Classical.choose_spec ((BTree.mult_pos_iff t a).mp (hc a))

def AnchorLeaf (t : BTree (Option α)) := {p : t.Leaf // t.label p = none}

noncomputable instance anchorFintype (t : BTree (Option α)) : Fintype (AnchorLeaf t) := by
  classical
  exact inferInstanceAs (Fintype {p : t.Leaf // t.label p = none})

theorem anchor_nonempty (t : BTree (Option α)) (hc : t.Covers) :
    Nonempty (AnchorLeaf t) :=
  ⟨⟨occurrence t hc none, occurrence_label t hc none⟩⟩

theorem nearest_exists (t : BTree (Option α)) (hc : t.Covers) (u : α) :
    ∃ a : AnchorLeaf t, ∀ b : AnchorLeaf t,
      t.depth (occurrence t hc (some u)) b.val ≤
        t.depth (occurrence t hc (some u)) a.val := by
  classical
  letI : Nonempty (AnchorLeaf t) := anchor_nonempty t hc
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image (Finset.univ : Finset (AnchorLeaf t))
    (fun b => t.depth (occurrence t hc (some u)) b.val) Finset.univ_nonempty
  exact ⟨a, fun b => ha b (Finset.mem_univ b)⟩

noncomputable def nearest (t : BTree (Option α)) (hc : t.Covers) (u : α) : AnchorLeaf t :=
  Classical.choose (nearest_exists t hc u)

theorem nearest_max (t : BTree (Option α)) (hc : t.Covers) (u : α) (b : AnchorLeaf t) :
    t.depth (occurrence t hc (some u)) b.val ≤
      t.depth (occurrence t hc (some u)) (nearest t hc u).val :=
  Classical.choose_spec (nearest_exists t hc u) b

/-- The semantic step: nearest-anchor ranks decrease along a displayed anchored triplet
whose two nonanchor labels are unique and have chosen the same anchor occurrence. -/
theorem nearest_rank_decreases (t : BTree (Option α)) (hc : t.Covers)
    {u v : α} (hu : t.mult (some u) = 1) (hv : t.mult (some v) = 1)
    (hd : t.Displays none (some u) (some v))
    (hs : nearest t hc u = nearest t hc v) :
    t.depth (occurrence t hc (some v)) (nearest t hc v).val <
      t.depth (occurrence t hc (some u)) (nearest t hc u).val := by
  rcases hd with ⟨z, p, q, hz, hp, hq, he, hlt⟩
  have hpu : p = occurrence t hc (some u) :=
    BTree.unique_leaf t (some u) hu hp (occurrence_label t hc (some u))
  have hqv : q = occurrence t hc (some v) :=
    BTree.unique_leaf t (some v) hv hq (occurrence_label t hc (some v))
  subst p; subst q
  have hm := nearest_max t hc u (⟨z, hz⟩ : AnchorLeaf t)
  have htri₁ := BTree.depth_ultrametric t (occurrence t hc (some u))
    (nearest t hc u).val (occurrence t hc (some v))
  rw [BTree.depth_symm t (nearest t hc u).val (occurrence t hc (some v))] at htri₁
  rw [BTree.depth_symm t z (occurrence t hc (some u))] at hlt
  rw [BTree.depth_symm t z (occurrence t hc (some v))] at he
  rw [BTree.depth_symm t z (occurrence t hc (some v))] at hlt
  rw [← hs]
  simp only at hm
  omega

def Repeated (t : BTree (Option α)) := {u : α // 1 < t.mult (some u)}

noncomputable instance repeatedFintype (t : BTree (Option α)) : Fintype (Repeated t) := by
  classical
  exact inferInstanceAs (Fintype {u : α // 1 < t.mult (some u)})

noncomputable def paletteAssign (t : BTree (Option α)) (hc : t.Covers) (u : α) :
    AnchorLeaf t ⊕ Repeated t :=
  if hu : t.mult (some u) = 1 then .inl (nearest t hc u)
  else .inr ⟨u, by have h := hc (some u); omega⟩

noncomputable def paletteHeight (t : BTree (Option α)) (hc : t.Covers) (u : α) : ℕ :=
  if t.mult (some u) = 1 then
    t.depth (occurrence t hc (some u)) (nearest t hc u).val else 0

theorem palette_decreases (E : α → α → Prop) (hl : ∀ u, ¬ E u u)
    (t : BTree (Option α)) (hc : t.Covers) (hd : AnchorConsistent E t)
    {u v : α} (he : E u v) (hs : paletteAssign t hc u = paletteAssign t hc v) :
    paletteHeight t hc v < paletteHeight t hc u := by
  classical
  by_cases hu : t.mult (some u) = 1
  · by_cases hv : t.mult (some v) = 1
    · have hn : nearest t hc u = nearest t hc v := by
        simpa [paletteAssign, hu, hv] using hs
      simpa [paletteHeight, hu, hv] using
        nearest_rank_decreases t hc hu hv (hd u v he) hn
    · simp [paletteAssign, hu, hv] at hs
  · by_cases hv : t.mult (some v) = 1
    · simp [paletteAssign, hu, hv] at hs
    · have huv : u = v := by
        have hsub : (⟨u, by have h := hc (some u); omega⟩ : Repeated t) =
            ⟨v, by have h := hc (some v); omega⟩ := by
          simp only [paletteAssign, dite_eq_right hu, dite_eq_right hv] at hs
          exact Sum.inr.inj hs
        exact congrArg Subtype.val hsub
      subst v
      exact False.elim (hl u he)

noncomputable def treeColoring (E : α → α → Prop) (hl : ∀ u, ¬ E u u)
    (t : BTree (Option α)) (hc : t.Covers) (hd : AnchorConsistent E t) :
    OrderedColoring E where
  Color := AnchorLeaf t ⊕ Repeated t
  finiteColor := inferInstance
  nonemptyColor := by
    obtain ⟨a⟩ := anchor_nonempty t hc
    exact ⟨.inl a⟩
  assign := paletteAssign t hc
  height := paletteHeight t hc
  decreases := fun u v he hs => palette_decreases E hl t hc hd he hs

theorem repeated_card_le (t : BTree (Option α)) :
    Fintype.card (Repeated t) ≤ ∑ u : α, (t.mult (some u) - 1) := by
  classical
  have hcard : Fintype.card (Repeated t) =
      ∑ u : α, if 1 < t.mult (some u) then (1 : ℕ) else 0 := by
    change Fintype.card {u : α // 1 < t.mult (some u)} = _
    rw [Fintype.card_subtype, Finset.sum_boole]
    rfl
  rw [hcard]
  apply Finset.sum_le_sum
  intro u _
  split_ifs <;> omega

theorem treeColoring_card_le (E : α → α → Prop) (hl : ∀ u, ¬ E u u)
    (t : BTree (Option α)) (hc : t.Covers) (hd : AnchorConsistent E t) :
    Fintype.card (treeColoring E hl t hc hd).Color ≤ t.duplications + 1 := by
  classical
  have hr := repeated_card_le t
  have hz := hc none
  have ha : Fintype.card (AnchorLeaf t) = t.mult none :=
    (BTree.mult_eq_card t none).symm
  change Fintype.card (AnchorLeaf t ⊕ Repeated t) ≤ _
  rw [Fintype.card_sum, ha]
  simp only [BTree.duplications, Fintype.sum_option]
  omega

/-- Every unrestricted solution yields a coloring.  No label is assumed protected. -/
theorem common_anchor_lower {α : Type} [Fintype α] [DecidableEq α] (E : α → α → Prop) (hl : ∀ u, ¬ E u u)
    (t : BTree (Option α)) (hc : t.Covers) (hd : AnchorConsistent E t) :
    Colorable E (t.duplications + 1) :=
  ⟨treeColoring E hl t hc hd, treeColoring_card_le E hl t hc hd⟩

end CherryBoundary
