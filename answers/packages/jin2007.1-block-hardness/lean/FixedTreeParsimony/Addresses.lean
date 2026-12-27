module

public import FixedTreeParsimony.Defs

set_option autoImplicit false

@[expose] public section

namespace FixedTreeParsimony

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

def down (b : Bool) (e : Edge) : Edge := (b :: e.1, b :: e.2)
def stem (b : Bool) : Edge := ([], [b])
def arm (l r : Tree) (b : Bool) := if b then r else l

@[simp] theorem addresses_root (t : Tree) : [] ∈ addresses t := by cases t <;> simp [addresses]

@[simp] theorem addresses_branch {l r : Tree} {b : Bool} {u : Address} :
    b :: u ∈ addresses (.fork l r) ↔ u ∈ addresses (arm l r b) := by
  cases b <;> simp [addresses, arm]

@[simp] theorem treeLabel_branch (l r : Tree) (b : Bool) (u : Address) :
    treeLabel (.fork l r) (b :: u) = treeLabel (arm l r b) u := by
  cases b <;> rfl

@[simp] theorem treeLabel_root (l r : Tree) : treeLabel (.fork l r) [] = none := rfl

theorem label_exists {t : Tree} {x : ℕ} (h : x ∈ leafLabels t) :
    ∃ u ∈ addresses t, treeLabel t u = some x := by
  induction t with
  | leaf y => simp [leafLabels] at h; exact ⟨[], addresses_root _, by simp [treeLabel, h]⟩
  | fork l r ih ir =>
    rcases List.mem_append.mp h with h|h
    · obtain ⟨u, hm, hl⟩ := ih h
      exact ⟨false :: u, addresses_branch.mpr hm, hl⟩
    · obtain ⟨u, hm, hl⟩ := ir h
      exact ⟨true :: u, addresses_branch.mpr hm, hl⟩

theorem edge_spec {t : Tree} {e : Edge} (h : e ∈ treeArcs t) :
    e.1 ∈ addresses t ∧ e.2 ∈ addresses t ∧ ∃ b : Bool, e.2 = e.1 ++ [b] := by
  rcases e with ⟨u,v⟩
  simp [treeArcs] at h
  exact ⟨h.1.1, h.1.2, h.2.elim (fun p => ⟨false,p⟩) (fun p => ⟨true,p⟩)⟩

theorem edge_unique {t : Tree} {e f : Edge} (he : e ∈ treeArcs t) (hf : f ∈ treeArcs t)
    (h : e.2 = f.2) : e = f := by
  obtain ⟨b, hb⟩ := (edge_spec he).2.2
  obtain ⟨c, hc⟩ := (edge_spec hf).2.2
  apply Prod.ext _ h
  simpa [hb, hc] using congrArg List.dropLast h

theorem edge_ne {t : Tree} {e : Edge} (he : e ∈ treeArcs t) : e.1 ≠ e.2 ∧ e.2 ≠ [] := by
  obtain ⟨b, hb⟩ := (edge_spec he).2.2
  constructor
  · intro h
    simpa [hb] using congrArg List.length h
  · simp [hb]

theorem has_parent {t : Tree} {u : Address} (hu : u ∈ addresses t) (hne : u ≠ []) :
    ∃ p, (p,u) ∈ treeArcs t := by
  induction t generalizing u with
  | leaf x => simp [addresses, hne] at hu
  | fork l r il ir =>
    cases u with
    | nil => contradiction
    | cons b u =>
      have hv := addresses_branch.mp hu
      by_cases hn : u = []
      · exact ⟨[], by cases b <;> subst u <;> simp [treeArcs]⟩
      have hi : ∃ p, (p,u) ∈ treeArcs (arm l r b) := by
        cases b
        · exact il hv hn
        · exact ir hv hn
      obtain ⟨p,hp⟩ := hi
      simp [treeArcs] at hp
      exact ⟨b :: p, by simp [treeArcs, hu, hp.1.1, hp.2]⟩

@[simp] theorem no_leaf_edges (x : ℕ) : treeArcs (.leaf x) = ∅ := by
  ext ⟨u,v⟩
  simp [treeArcs, addresses]
  grind

@[simp] theorem stem_mem (l r : Tree) (b : Bool) : stem b ∈ treeArcs (.fork l r) := by
  cases b <;> simp [treeArcs, stem]

@[simp] theorem down_mem {l r : Tree} {b : Bool} {e : Edge} :
    down b e ∈ treeArcs (.fork l r) ↔ e ∈ treeArcs (arm l r b) := by
  simp [treeArcs, down]

theorem edge_cases {l r : Tree} {e : Edge} (h : e ∈ treeArcs (.fork l r)) :
    (∃ b, e = stem b) ∨ (∃ b, ∃ f ∈ treeArcs (arm l r b), e = down b f) := by
  rcases e with ⟨u,v⟩
  obtain ⟨c,hc⟩ := (edge_spec h).2.2
  change v = u ++ [c] at hc
  subst v
  cases u with
  | nil => exact Or.inl ⟨c, rfl⟩
  | cons b u => exact Or.inr ⟨b, (u,u ++ [c]), down_mem.mp h, rfl⟩

theorem fork_edges (l r : Tree) :
    treeArcs (.fork l r) =
      ({stem false,stem true} ∪ (treeArcs l).image (down false)) ∪
        (treeArcs r).image (down true) := by
  ext e
  simp only [mem_union, mem_insert, mem_singleton, mem_image]
  constructor
  · intro h
    rcases edge_cases h with ⟨b,rfl⟩ | ⟨b,f,hf,rfl⟩
    · cases b <;> simp
    · cases b
      · exact Or.inl (Or.inr ⟨_,hf,rfl⟩)
      · exact Or.inr ⟨_,hf,rfl⟩
  · rintro (((rfl|rfl)|⟨f,hf,rfl⟩)|⟨f,hf,rfl⟩)
    · exact stem_mem _ _ _
    · exact stem_mem _ _ _
    · exact down_mem.mpr hf
    · exact down_mem.mpr hf

theorem fork_sum (l r : Tree) (w : Edge → ℕ) :
    ∑ e ∈ treeArcs (.fork l r), w e =
      w (stem false) + w (stem true) +
      (∑ e ∈ treeArcs l, w (down false e)) + ∑ e ∈ treeArcs r, w (down true e) := by
  have hi (b) : Function.Injective (down b) := by
    rintro ⟨x,y⟩ ⟨u,v⟩
    simp [down]
  rw [fork_edges, sum_union, sum_union, sum_insert, sum_singleton, sum_image (hi _).injOn,
    sum_image (hi _).injOn]
  · simp [stem]
  · simp [disjoint_left, stem, down]
  · simp [disjoint_left, stem, down]
    grind

end
end FixedTreeParsimony
