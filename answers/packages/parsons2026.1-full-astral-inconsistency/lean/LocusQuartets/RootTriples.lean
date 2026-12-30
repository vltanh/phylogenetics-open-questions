module

public import LocusQuartets.RootCounting
public import LocusQuartets.RootNodes
public import Mathlib.Data.Fintype.Fin

@[expose] public section

namespace LocusQuartets.Root

/-- The lineage of the selected copy of each species. -/
def chosen (u : Pick) : Fin 4 → ℕ
  | 0 => u.1
  | 1 => u.2.1
  | 2 => u.2.2.1
  | _ => u.2.2.2

def below (u : Pick) (m : ℕ) : Finset (Fin 4) :=
  Finset.univ.filter fun i => chosen u i ∈ lineages m

theorem below_card (u : Pick) (m : ℕ) : (below u m).card = hits u m := by
  rw [below, Finset.card_filter, Fin.sum_univ_four]
  simp only [hits, colors, marked, present_single]
  rfl

theorem below_union (u : Pick) (a b : ℕ) :
    below u (a ||| b) = below u a ∪ below u b := by
  ext
  simp only [below, Finset.mem_filter, Finset.mem_univ, true_and, lineages_union, Finset.mem_union]

theorem below_disjoint (u : Pick) {a b : ℕ} (h : Disjoint (lineages a) (lineages b)) :
    Disjoint (below u a) (below u b) := by
  exact Finset.disjoint_left.mpr fun _ ha hb =>
    Finset.disjoint_left.mp h (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2

/-- A specified set of marks is below this fork but below neither child. -/
def AtFork (u : Pick) (q : Finset (Fin 4)) (a b : ℕ) : Prop :=
  q ⊆ below u (a ||| b) ∧ ¬q ⊆ below u a ∧ ¬q ⊆ below u b

theorem triple_at_iff (u : Pick) {a b : ℕ} (hd : Disjoint (lineages a) (lineages b)) :
    (∃ q, q.card = 3 ∧ AtFork u q a b) ↔
      0 < hits u a ∧ 0 < hits u b ∧ 3 ≤ hits u (a ||| b) := by
  simp only [AtFork, ← below_card, below_union, Finset.card_pos]
  constructor
  · rintro ⟨q,hq,hu,ha,hb⟩
    obtain ⟨i,hi,hi'⟩ := Finset.not_subset.mp ha
    obtain ⟨j,hj,hj'⟩ := Finset.not_subset.mp hb
    exact ⟨⟨j,(Finset.mem_union.mp (hu hj)).resolve_right hj'⟩,
      ⟨i,(Finset.mem_union.mp (hu hi)).resolve_left hi'⟩,
      hq ▸ Finset.card_le_card hu⟩
  · rintro ⟨⟨i,hi⟩,⟨j,hj⟩,h⟩
    have he := below_disjoint u hd
    have hi' : i ∉ below u b := Finset.disjoint_left.mp he hi
    have hj' : j ∉ below u a := Finset.disjoint_right.mp he hj
    have hij : i ≠ j := by rintro rfl; exact hi' hj
    have hs : ({i,j} : Finset (Fin 4)) ⊆ below u a ∪ below u b := by
      exact Finset.insert_subset (Finset.mem_union_left _ hi)
        (Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ hj))
    obtain ⟨q,hq,hu,hc⟩ := Finset.exists_subsuperset_card_eq hs
      (by rw [Finset.card_pair hij]; decide) h
    exact ⟨q,hc,hu,fun ha => hj' (ha (hq (by simp))), fun hb => hi' (hb (hq (by simp)))⟩

/-- The chosen quartet passes the tag test precisely when every triple
whose most recent common ancestor occurs in the root genealogy has a
speciation as that ancestor. -/
theorem tripleTags_iff {t : Tree} {m : ℕ} (ht : t.On m) (p : Pattern) (u : Pick) :
    tripleTags p u t = true ↔
      ∀ l r, Tree.join l r ∈ t.nodes → ∀ q, q.card = 3 →
        AtFork u q l.mask r.mask → spec p l.mask r.mask = true := by
  induction ht with
  | leaf => simp [tripleTags, Tree.nodes]
  | @join m i j l r _ hd _ hl hr ihl ihr =>
    rw [← hl.mask_eq, ← hr.mask_eq] at hd
    simp only [tripleTags, Bool.and_eq_true, ihl, ihr, Tree.nodes, Finset.mem_insert,
      Finset.mem_union, Tree.join.injEq]
    constructor
    · rintro ⟨⟨hf,h₁⟩,h₂⟩ a b (⟨rfl,rfl⟩|ha|hb) q hc hq
      · rwa [ite_eq_left ((triple_at_iff u hd).mp ⟨q,hc,hq⟩)] at hf
      · exact h₁ a b ha q hc hq
      · exact h₂ a b hb q hc hq
    · intro h
      refine ⟨⟨?_,fun a b ha => h a b (.inr (.inl ha))⟩, fun a b hb => h a b (.inr (.inr hb))⟩
      split
      next he =>
        obtain ⟨q,hq,hc⟩ := (triple_at_iff u hd).mpr he
        exact h l r (.inl ⟨rfl,rfl⟩) q hq hc
      rfl

end LocusQuartets.Root
