module
public import BackboneDegree.Count
@[expose] public noncomputable section
namespace BackboneDegree
open Finset Shape
open scoped Classical
variable {α : Type} [DecidableEq α] {s u v : Finset α} {x y : α}
  {key : α → ℕ} {P : Finset α → Prop} {t l b : Shape α}


def nested (u v : Finset α) : Prop := u ⊆ v ∨ v ⊆ u ∨ Disjoint u v

omit [DecidableEq α] in
theorem nested.symm (h : nested s u) : nested u s := by
  rcases h with h|h|h
  · exact .inr (.inl h)
  · exact .inl h
  exact .inr (.inr h.symm)

theorem singleton_nested : nested {x} u := by
  by_cases h : x ∈ u
  · exact .inl (singleton_subset_iff.mpr h)
  exact .inr (.inr (by simpa using h))

theorem fork_clade : s ∈ (Shape.fork l b).clades ↔
    s = taxa l ∪ taxa b ∨ s ∈ l.clades ∨ s ∈ b.clades := by
  simp [clades,taxa]

theorem clade_sub (h : s ∈ t.clades) : s ⊆ taxa t := by
  induction t with
  | tip a => simp [clades] at h; simp [h]
  | fork l b il ib =>
    rw [taxa_fork]
    rcases fork_clade.mp h with rfl|h|h
    · exact Subset.refl _
    · exact Subset.trans (il h) subset_union_left
    · exact Subset.trans (ib h) subset_union_right

theorem clade_pair (hd : t.labels.Nodup) (hs : s ∈ t.clades) (hu : u ∈ t.clades) :
    nested s u := by
  induction t with
  | tip a => simp [clades] at hs; rw [hs]; exact singleton_nested
  | fork l b il ib =>
    obtain ⟨hl,hb,dis⟩ := fork_nodup.mp hd
    have ss := clade_sub hs
    have su := clade_sub hu
    rw [taxa_fork] at ss su
    rcases fork_clade.mp hs with rfl|h|h
    · exact .inr (.inl su)
    · rcases fork_clade.mp hu with rfl|g|g
      · exact .inl ss
      · exact il hl h g
      exact .inr (.inr (Disjoint.mono (clade_sub h) (clade_sub g) dis))
    · rcases fork_clade.mp hu with rfl|g|g
      · exact .inl ss
      · exact .inr (.inr (Disjoint.mono (clade_sub h) (clade_sub g) dis.symm))
      exact ib hb h g

theorem choose_child (h : s ⊆ u ∪ v)
    (hu : nested s u) (hv : nested s v) :
    s = u ∪ v ∨ s ⊆ u ∨ s ⊆ v := by
  by_cases left : s ⊆ u
  · exact .inr (.inl left)
  by_cases right : s ⊆ v
  · exact .inr (.inr right)
  have uu : u ⊆ s := by
    rcases hu with a|a|a
    · contradiction
    · exact a
    exact (right (fun _ hx => (mem_union.mp (h hx)).resolve_left
      (disjoint_left.mp a hx))).elim
  have vv : v ⊆ s := by
    rcases hv with a|a|a
    · contradiction
    · exact a
    exact (left (fun _ hx => (mem_union.mp (h hx)).resolve_right
      (disjoint_left.mp a hx))).elim
  exact .inl (Subset.antisymm h (union_subset uu vv))

theorem displayed (hn : s.Nonempty) (hs : s ⊆ taxa t)
    (hc : ∀ a ∈ t.clades, nested s a) : s ∈ t.clades := by
  induction t with
  | tip a =>
    rw [taxa_tip] at hs
    have he := Subset.antisymm hs (singleton_subset_iff.mpr
      (by obtain ⟨x,hx⟩ := hn; exact (mem_singleton.mp (hs hx)) ▸ hx))
    simp [clades,he]
  | fork l b il ib =>
    rw [taxa_fork] at hs
    have hl (a) (h : a ∈ l.clades) := hc _ (fork_clade.mpr (.inr (.inl h)))
    have hb (a) (h : a ∈ b.clades) := hc _ (fork_clade.mpr (.inr (.inr h)))
    rw [fork_clade]
    exact (choose_child hs (hl _ root_mem) (hb _ root_mem)).imp_right
      (Or.imp (fun h => il h hl) (fun h => ib h hb))

end BackboneDegree
