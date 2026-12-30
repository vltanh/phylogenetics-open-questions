module

public import WangNetworkSpine.Components

set_option autoImplicit false

@[expose] public section

namespace WangNetworkSpineChallenge
noncomputable section
open Finset
open scoped Classical

variable {n m : ℕ} {M : Matrix n m} {parts : Finset (Sites m)}
  {C D R : Sites m} {x y a b z : Fin m} {i j : Fin n}
  {A B Y : Labels n}


lemma cluster_cases (h : A ∈ clusters M parts) :
    A = univ ∨ (∃ i, A = {i}) ∨ ∃ C ∈ parts, Region M C A := by
  simp only [clusters,mem_insert,mem_union,mem_image,mem_filter,mem_biUnion] at h
  rcases h with rfl|((⟨i,_,rfl⟩|⟨C,⟨e,_⟩,rfl⟩)|⟨C,e,t⟩)
  · exact .inl rfl
  · exact .inr (.inl ⟨i,rfl⟩)
  · exact .inr (.inr ⟨C,e,.inl rfl⟩)
  · exact .inr (.inr ⟨C,(nontriv_iff.mp e).1,t⟩)

lemma union_mem (hc : C ∈ nontrivial parts) (M : Matrix n m) :
    componentUnion M C ∈ clusters M parts :=
  mem_insert_of_mem (mem_union_right _ (mem_biUnion.mpr ⟨C,hc,mem_insert_self _ _⟩))

lemma fibre_mem (hc : C ∈ nontrivial parts) (h : A ∈ fibres M C) :
    A ∈ clusters M parts :=
  mem_insert_of_mem (mem_union_right _ (mem_biUnion.mpr ⟨C,hc,mem_insert_of_mem h⟩))

lemma singleton_or (i : Fin n) (A : Labels n) : Disjoint {i} A ∨ {i} ⊆ A := by
  by_cases h : i ∈ A <;> simp [h]

lemma unions_distinct (hp : ConflictPartition M parts) (hc : C ∈ nontrivial parts)
    (hd : D ∈ nontrivial parts) (h : componentUnion M C = componentUnion M D) : C = D := by
  by_contra e
  have a := (nontriv_iff.mp hc).1
  have b := (nontriv_iff.mp hd).1
  rcases le_total (priority M C) (priority M D) with x|x
  · obtain ⟨p,t⟩ := below_union hp a b e x
    exact union_varies hp hd p (h ▸ t)
  · obtain ⟨p,t⟩ := below_union hp b a (Ne.symm e) x
    exact union_varies hp hc p (h.symm ▸ t)

/-- `lem:laminar` The attachment regions form a laminar family with distinct nontrivial unions. -/
theorem Proof.attachment_family_laminar {n m : ℕ} (M : Matrix n m)
    (_hnorm : Nonredundant M) (parts : Finset (Sites m)) (hp : ConflictPartition M parts) :
    Laminar (clusters M parts) ∧
      ∀ C ∈ nontrivial parts, ∀ D ∈ nontrivial parts,
        componentUnion M C = componentUnion M D → C = D := by
  refine ⟨?_,fun _ c _ d => unions_distinct hp c d⟩
  intro A a B b
  rcases cluster_cases a with rfl|⟨i,rfl⟩|⟨C,p,e⟩
  · exact Or.inr (Or.inr (subset_univ _))
  · exact (singleton_or i B).imp id Or.inl
  rcases cluster_cases b with rfl|⟨i,rfl⟩|⟨D,q,g⟩
  · exact Or.inr (Or.inl (subset_univ _))
  · exact (singleton_or i A).imp (fun t => t.symm) Or.inr
  · exact e.compare hp p q g

lemma region_inside (hp : ConflictPartition M parts) (hc : C ∈ nontrivial parts)
    (hd : D ∈ parts) (r : Region M D A) (s : A ⊂ componentUnion M C) :
    ∃ p, A ⊆ fibre M C p := by
  by_cases e : C = D
  · subst D
    rcases r with rfl|k
    · exact False.elim (s.2 Subset.rfl)
    obtain ⟨p,_,_,rfl⟩ := fibres_iff.mp k
    exact ⟨p,Subset.rfl⟩
  have h := (nontriv_iff.mp hc).1
  rcases le_total (priority M D) (priority M C) with d|d
  · obtain ⟨p,j⟩ := below_union hp hd h (Ne.symm e) d
    exact ⟨p,r.sub.trans j⟩
  obtain ⟨p,j⟩ := below_union hp h hd e d
  have t : Region M C (componentUnion M C) := Or.inl rfl
  rcases t.nest r j with k|k
  · exact ⟨∅,fun _ z => fibre_zero.mpr (disjoint_left.mp k.symm z)⟩
  · exact False.elim (s.2 k)

lemma fibre_partition (hp : ConflictPartition M parts) (hc : C ∈ nontrivial parts)
    (h : A ∈ clusters M parts) (s : A ⊂ componentUnion M C) :
    ∃ B ∈ fibres M C, A ⊆ B := by
  by_cases e : A.Nonempty
  · obtain ⟨i,j⟩ := e
    have k : ∃ p, A ⊆ fibre M C p := by
      rcases cluster_cases h with rfl|⟨a,rfl⟩|⟨D,u,w⟩
      · exact False.elim (s.2 (subset_univ _))
      · exact ⟨M.row a ∩ C,singleton_subset_iff.mpr (fibre_iff.mpr rfl)⟩
      · exact region_inside hp hc u w s
    obtain ⟨p,t⟩ := k
    have v : p ≠ ∅ := by rintro rfl; exact fibre_zero.mp (t j) (s.1 j)
    exact ⟨_,fibres_iff.mpr ⟨p,profile_iff.mpr ⟨_,fibre_iff.mp (t j)⟩,v,rfl⟩,t⟩
  obtain ⟨x,a,y,_,q⟩ := pair_in hp hc
  obtain ⟨i,b⟩ := q.1
  have t : M.row i ∩ C ≠ ∅ := ne_empty_iff_nonempty.mpr
    ⟨x,mem_inter.mpr ⟨support_iff.mp (mem_inter.mp b).1,a⟩⟩
  exact ⟨_,fibres_iff.mpr ⟨_,profile_mem M C i,t,rfl⟩,fun _ w => False.elim (e ⟨_,w⟩)⟩

lemma fibre_strict (hp : ConflictPartition M parts) (hc : C ∈ nontrivial parts)
    (h : A ∈ fibres M C) : A ⊂ componentUnion M C := by
  obtain ⟨p,_,t,rfl⟩ := fibres_iff.mp h
  exact ⟨fibre_region t,union_varies hp hc _⟩

lemma fibre_antichain (h : A ∈ fibres M C) (g : B ∈ fibres M C) (d : A ⊆ B) :
    A = B := by
  obtain ⟨p,t,_,rfl⟩ := fibres_iff.mp h
  obtain ⟨q,_,_,rfl⟩ := fibres_iff.mp g
  obtain ⟨i,rfl⟩ := profile_iff.mp t
  rw [fibre_iff.mp (d (show i ∈ fibre M C (M.row i ∩ C) from fibre_iff.mpr rfl))]

/-- `lem:children` Each nontrivial union has exactly its nonzero profile fibres as children. -/
theorem Proof.fibre_children_exact {n m : ℕ} (M : Matrix n m)
    (_hnorm : Nonredundant M) (parts : Finset (Sites m)) (hp : ConflictPartition M parts)
    (C : Sites m) (hc : C ∈ nontrivial parts) :
    ∀ D : Labels n,
      childOf (clusters M parts) D (componentUnion M C) ↔ D ∈ fibres M C := by
  intro D
  constructor
  · rintro ⟨a,b,h⟩
    obtain ⟨B,e,c⟩ := fibre_partition hp hc a b
    have t : B ⊆ D := by
      by_contra f
      exact h ⟨B,fibre_mem hc e,⟨c,f⟩,fibre_strict hp hc e⟩
    exact (Subset.antisymm t c) ▸ e
  intro a
  refine ⟨fibre_mem hc a,fibre_strict hp hc a,?_⟩
  rintro ⟨E,u,s,t⟩
  obtain ⟨B,e,c⟩ := fibre_partition hp hc u t
  exact s.2 (c.trans (fibre_antichain a e (s.1.trans c)).symm.subset)

end
end WangNetworkSpineChallenge
