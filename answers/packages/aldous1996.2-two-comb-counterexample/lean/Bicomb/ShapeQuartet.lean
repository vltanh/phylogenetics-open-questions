module

public import Bicomb.ShapeRestriction

@[expose] public noncomputable section

namespace Bicomb.Shape
open scoped Classical

variable {x y : Labels} {a b : Hierarchy}

def Single (x : Labels) (a : Hierarchy) : Prop :=
  ∃ l : List ℕ, l.Nodup ∧ l.toFinset = x ∧ comb l = a

def quartet (i j k l : ℕ) : Hierarchy := fork {i, j} {k, l} (cherry i j) (cherry k l)

def HasQuartet (x : Labels) (a : Hierarchy) : Prop :=
  ∃ i j k l : ℕ, [i,j,k,l].Nodup ∧ ({i,j} ∪ {k,l} : Labels) ⊆ x ∧
    restrictTree a ({i,j} ∪ {k,l}) = quartet i j k l

theorem join_single (hs : Single x a) (ht : Single y b) (hd : Disjoint x y) :
    ∃ l r, Represents (x ∪ y) (fork x y a b) l r ∧ x.card = l.length ∧ y.card = r.length := by
  obtain ⟨u, hu, rfl, rfl⟩ := hs
  obtain ⟨v, hv, rfl, rfl⟩ := ht
  exact ⟨u, v, ⟨hu, hv, hd, rfl, rfl⟩, List.toFinset_card_of_nodup hu,
    List.toFinset_card_of_nodup hv⟩

theorem quartet_from_split (ha : Binary x a) (hb : Binary y b) (hd : Disjoint x y)
    (hx : 1 < x.card) (hy : 1 < y.card) : HasQuartet (x ∪ y) (fork x y a b) := by
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hx
  obtain ⟨k, hk, l, hl, hkl⟩ := Finset.one_lt_card.mp hy
  have hs : ({i,j} : Labels) ⊆ x :=
    Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj)
  have ht : ({k,l} : Labels) ⊆ y :=
    Finset.insert_subset hk (Finset.singleton_subset_iff.mpr hl)
  refine ⟨i, j, k, l, ?_, Finset.union_subset_union hs ht, ?_⟩
  · have hne := Finset.disjoint_iff_ne.mp hd
    simp [hij, hkl, hne i hi k hk, hne i hi l hl, hne j hj k hk, hne j hj l hl]
  · rw [restrict_fork ha hb hd hs ht (by simp), restrict_pair ha hi hj, restrict_pair hb hk hl]
    rfl

theorem lift_quartet (ha : Binary x a) (hb : Binary y b) (hd : Disjoint x y)
    (hq : HasQuartet x a) : HasQuartet (x ∪ y) (fork x y a b) := by
  obtain ⟨i, j, k, l, hn, hs, he⟩ := hq
  exact ⟨i, j, k, l, hn, hs.trans Finset.subset_union_left,
    (restrict_left ha hb hd hs (by simp)).trans he⟩

/-- A tree with no balanced quartet has a comb order. -/
theorem comb_or_quartet (ha : Binary x a) : Single x a ∨ HasQuartet x a := by
  induction ha with
  | leaf i => exact .inl ⟨[i], by simp, by simp, by simp [comb]⟩
  | @node x y a b ha hb hd iha ihb =>
    rcases iha with hs | hq
    · rcases ihb with ht | hq
      · obtain ⟨u, v, hv, hx, hy⟩ := join_single hs ht hd
        by_cases hbr : branching (x ∪ y) (fork x y a b)
        · have hc := (branching_iff hv).mp hbr
          exact .inr (quartet_from_split ha hb hd (by omega) (by omega))
        · have hne := tips (Binary.node ha hb hd)
          obtain ⟨w, hw⟩ := hv.single_arm hne hbr
          have hu : w.toFinset = x ∪ y := by simpa using hw.2.2.2.1
          have hn : w ≠ [] := by intro he; rw [he] at hu; exact hne.ne_empty hu.symm
          exact .inl ⟨w, hw.1, hu, (Represents.of_comb hw.1 hu hn).2.2.2.2.symm.trans hw.2.2.2.2⟩
      · rw [Finset.union_comm, fork_comm]
        exact .inr (lift_quartet hb ha hd.symm hq)
    · exact .inr (lift_quartet ha hb hd hq)

end Bicomb.Shape
