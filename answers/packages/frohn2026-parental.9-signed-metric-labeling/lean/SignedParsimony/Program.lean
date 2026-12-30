module

public import SignedParsimony.Topology
public import SignedParsimony.ProgramDefs

set_option autoImplicit false

@[expose] public section

namespace SignedParsimony

open Finset Relation
open scoped Classical

variable {N : Network} {S : Finset ℕ} {label : Character} {A : Lineage} {x : Bits}
  {u v w : ℕ}

lemma tree_monotone (b : N.Binary) (f : sourceLineage N S label A)
    (h : ReflTransGen (treeArc N) u v) : (A v).card ≤ (A u).card := by
  induction h with
  | refl => exact le_rfl
  | tail _ e ih =>
    have hh := f.2.2.2 _ (mem_erase.mpr ⟨target_ne b e.1,target_in e.1⟩)
    rw [tree_parent b e,sum_singleton] at hh
    exact hh.trans ih

/-- `lem:source` -/
theorem tree_child_nonempty (N : Network) (t : N.TreeChild) (S : Finset ℕ)
    (label : Character) (A : Lineage) :
    sourceLineage N S label A ↔ validLineage N S label A := by
  constructor
  · intro h
    refine ⟨h.1,fun v hv => ⟨?_,h.2.1 v hv⟩,h.2.2⟩
    obtain ⟨w,hw,p⟩ := tree_leaf t hv
    exact card_pos.mp (le_trans (by simp [h.2.2.1 _ hw] : 1 ≤ (A w).card)
      (tree_monotone t.1 h p))
  intro h
  exact ⟨h.1,fun v hv => (h.2.1 v hv).2,h.2.2⟩

lemma mass_filter (x : Bits) (B : Finset Atom) :
    mass x B = (B.filter fun a => x a = true).card := by
  rw [card_filter]
  rfl

lemma mass_bound (x : Bits) (B : Finset Atom) : mass x B ≤ B.card := by
  rw [mass_filter]
  exact card_filter_le _ _

@[simp] lemma mass_singleton (x : Bits) (a : Atom) :
    mass x {a} = bitVal (x a) := by simp [mass]

lemma mass_positive (x : Bits) (B : Finset Atom) :
    0 < mass x B ↔ ∃ a ∈ B, x a = true := by
  simp [mass_filter,card_pos,Finset.Nonempty]

lemma marker_mass (x : Bits) (S : Finset ℕ) (v : ℕ) :
    mass x (markers S v) = (readLineage S x v).card := by
  unfold mass markers readLineage
  rw [sum_image,card_filter]
  · rfl
  intro a _ b _ h
  exact (Atom.member.inj h).2

lemma capacity_mass (x : Bits) (N : Network) (S : Finset ℕ) (v : ℕ) :
    mass x (capacities N S v) = ∑ u ∈ N.parents v, (readLineage S x u).card := by
  unfold mass capacities readLineage
  rw [sum_image,sum_product]
  · simp_rw [card_filter]
    rfl
  intro a _ b _ h
  exact Prod.ext (Atom.member.inj h).1 (Atom.member.inj h).2

lemma fee_mass (x : Bits) (N : Network) (S : Finset ℕ) :
    mass x (fees N S) = ∑ v ∈ N.nodes.erase N.root, (S.filter fun s =>
      x (.change v s) = true).card := by
  unfold mass fees
  rw [sum_image,sum_product]
  · simp_rw [card_filter]
    rfl
  intro a _ b _ h
  exact Prod.ext (Atom.change.inj h).1 (Atom.change.inj h).2

lemma intro_iff (x : Bits) (N : Network) (S : Finset ℕ) (v s : ℕ) (hs : s ∈ S) :
    (introRow N v s).OK x ↔
      (s ∈ readLineage S x v \ incoming N (readLineage S x) v → x (.change v s) = true) := by
  have pos := mass_positive x (insert (.change v s) (history N v s))
  simp only [introRow,Row.OK,↓reduceIte,mass_singleton]
  cases h : x (.member v s)
  · simp [bitVal,readLineage,h]
  change 0 < mass x (insert (.change v s) (history N v s)) ↔ _
  rw [pos]
  simp [readLineage,h,hs,incoming,history]
  constructor
  · rintro (h'|⟨u,hu,h'⟩) no
    · exact h'
    simp [no u hu] at h'
  intro g
  by_cases ex : ∃ u, (u,v) ∈ N.arcs ∧ x (.member u s) = true
  · exact .inr ex
  simp at ex
  exact .inl (g ex)

lemma all_rows (N : Network) (S : Finset ℕ) (label : Character) (x : Bits)
    (labels : ∀ v ∈ N.leaves, label v ∈ S) :
    satisfies (rows N S label) x ↔
      x .one = true ∧ sourceLineage N S label (readLineage S x) ∧
        ∀ v ∈ N.nodes.erase N.root, ∀ s ∈ readLineage S x v \ incoming N (readLineage S x) v,
          x (.change v s) = true := by
  let A := readLineage S x
  have sub (v : ℕ) : A v ⊆ S := filter_subset _ _
  unfold satisfies rows
  simp only [forall_mem_union,mem_singleton,forall_eq,forall_mem_image]
  constructor
  · rintro ⟨one,⟨⟨⟨⟨hr,hp⟩,hn⟩,hl⟩,hc⟩⟩
    simp only [Row.OK,marker_mass,capacity_mass,mass_singleton,one,bitVal,
      Bool.false_eq_true,↓reduceIte] at hr hp hn hl
    refine ⟨one,⟨hr,fun v _ => sub v,?_,hp⟩,?_⟩
    · intro v hv
      have hm : x (.member v (label v)) = true := by
        simpa using hl hv
      exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr
        (mem_filter.mpr ⟨labels v hv,hm⟩)) (by simpa [readLineage] using (hn hv).le)).symm
    intro v hv s hs
    exact (intro_iff x N S v s (sub v (mem_sdiff.mp hs).1)).mp (@hc (v,s) (mem_product.mpr
      ⟨hv,sub v (mem_sdiff.mp hs).1⟩)) hs
  rintro ⟨one,h,hc⟩
  refine ⟨one,⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩⟩
  · simpa [Row.OK,marker_mass,one,bitVal] using h.1
  · simpa [Row.OK,marker_mass,capacity_mass] using h.2.2.2
  · intro v hv
    simp [Row.OK,marker_mass,h.2.2.1 _ hv,one,bitVal]
  · intro v hv
    have hm : label v ∈ A v := by simp [A,h.2.2.1 _ hv]
    simp [Row.OK,one,(mem_filter.mp hm).2]
  rintro ⟨v,s⟩ hvs
  obtain ⟨hv,hs⟩ := mem_product.mp hvs
  exact (intro_iff x N S v s hs).mpr (hc v hv s)

end SignedParsimony
