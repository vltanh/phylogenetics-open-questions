module

public import FixedTreeParsimony.Tables
public import FixedTreeParsimony.Words

set_option autoImplicit false

@[expose] public section

namespace FixedTreeParsimony

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

def toggle (g : Augmentation) (use : Arc → Prop) :=
  g.vertical.filter (permitted use g) ∪ g.transfers.filter use

variable {g : Augmentation} {T : Tree} {B : ℕ} {a : Finset Arc} {m : ℕ}

theorem matching (hg : g.valid T B) {e f : Arc} (he : e ∈ g.transfers)
    (hf : f ∈ g.transfers) (h : e.2 = f.2) : e = f := by
  by_contra hn
  exact ((hg.2.2.2.1 _ he).2.2.2.2.2.2 _ hf hn).2.2.2 h

theorem chosen_previous (ha : g.isSwitching a) {e f : Arc}
    (he : e ∈ a) (hf : f ∈ a) (hv : e.2 ∈ g.vertices) (hne : e.2 ≠ g.root)
    (h : e.2 = f.2) : e = f := by
  obtain ⟨d,hd⟩ := card_eq_one.mp (ha.2 _ hv hne)
  have h1 : e ∈ a.filter (fun x => x.2 = e.2) := mem_filter.mpr ⟨he,rfl⟩
  have h2 : f ∈ a.filter (fun x => x.2 = e.2) := mem_filter.mpr ⟨hf,h.symm⟩
  rw [hd,mem_singleton] at h1 h2
  exact h1.trans h2.symm

theorem recover_toggle (hg : g.valid T B) (ha : g.isSwitching a) :
    toggle g (· ∈ a) = a := by
  obtain ⟨s⟩ := hg.1.wiring
  ext d
  simp only [toggle,mem_union,mem_filter]
  constructor
  · rintro (⟨hd,h⟩|⟨_,hd⟩)
    · obtain ⟨_,hv,hne⟩ := s.points hd
      obtain ⟨e,he,h1⟩ := prev (ha.2 _ hv hne)
      rcases mem_union.mp (ha.1 he) with h2|h2
      · exact s.one_in h2 hd h1 ▸ he
      · exact (h _ h2 he h1).elim
    · exact hd
  · intro hd
    rcases mem_union.mp (ha.1 hd) with he|he
    · obtain ⟨_,hv,hne⟩ := s.points he
      left
      refine ⟨he,?_⟩
      intro f hf h1 h
      have heq := chosen_previous ha hd h1 hv hne h.symm
      exact disjoint_left.mp hg.2.2.1 he (heq.symm ▸ hf)
    · exact Or.inr ⟨he,hd⟩

theorem switch_toggle (hg : g.valid T B) (use : Arc → Prop) :
    g.isSwitching (toggle g use) := by
  obtain ⟨s⟩ := hg.1.wiring
  refine ⟨union_subset (Subset.trans (filter_subset _ _) subset_union_left)
    (Subset.trans (filter_subset _ _) subset_union_right),?_⟩
  intro v hv hne
  by_cases h : ∃ f ∈ g.transfers, use f ∧ f.2 = v
  · obtain ⟨f,hf,h1,rfl⟩ := h
    refine card_eq_one.mpr ⟨f,?_⟩
    ext e
    simp only [toggle,mem_filter,mem_union,mem_singleton]
    constructor
    · rintro ⟨⟨_,h2⟩|⟨he,_⟩,h⟩
      · exact (h2 _ hf h1 h.symm).elim
      · exact matching hg he hf h
    · rintro rfl
      exact ⟨Or.inr ⟨hf,h1⟩,rfl⟩
  obtain ⟨x,hx⟩ := s.has_in hv hne
  refine card_eq_one.mpr ⟨(x,v),?_⟩
  ext e
  simp only [toggle,mem_filter,mem_union,mem_singleton]
  constructor
  · rintro ⟨⟨he,_⟩|⟨he,h2⟩,h'⟩
    · exact s.one_in he hx h'
    · exact (h ⟨_,he,h2,h'⟩).elim
  · rintro rfl
    exact ⟨Or.inl ⟨hx,fun _ he h2 heq => h ⟨_,he,h2,heq⟩⟩,rfl⟩

theorem charge_sum (U : Fin m → Arc → Prop) (σ : Fin m → Vertex → Bool)
    (A : Finset Arc) :
    ∑ e ∈ A, charge U σ e =
    ∑ i, ((A.filter (U i)).filter (fun e => σ i e.1 ≠ σ i e.2)).card := by
  have hh (e : Arc) :
      charge U σ e = ∑ i, if U i e ∧ σ i e.1 ≠ σ i e.2 then 1 else 0 := by
    simp only [charge,sum_boole,Nat.cast_id]
  simp only [hh]
  rw [sum_comm]
  simp only [sum_boole,Nat.cast_id,filter_filter]

theorem toggle_cost (hg : g.valid T B) (U : Fin m → Arc → Prop)
    (σ : Fin m → Vertex → Bool) :
    costByArc g U σ = ∑ i, changes (toggle g (U i)) (σ i) := by
  rw [costByArc,charge_sum,charge_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [changes,toggle,filter_union]
  exact (card_union_of_disjoint (Disjoint.mono
    (Subset.trans (filter_subset _ _) (filter_subset _ _))
    (Subset.trans (filter_subset _ _) (filter_subset _ _)) hg.2.2.1)).symm

theorem toggle_iff {e : Arc} {U : Arc → Prop} :
    e ∈ toggle g U ↔ e ∈ g.vertical ∧ permitted U g e ∨ e ∈ g.transfers ∧ U e := by
  rw [toggle,mem_union,mem_filter,mem_filter]

end
end FixedTreeParsimony
