module

public import ExplicitCover.Diamond

set_option autoImplicit false

@[expose] public section

namespace ExplicitCover
open Finset Raw

lemma exact_leaves {T U : Tree} {A : Finset ℕ} (t : T.restrict A = some U) :
    U.leaves = T.leaves ∩ A := by
  induction T generalizing U with
  | tip x =>
    rw [Tree.restrict] at t
    split at t
    · rename_i e
      cases t
      ext y
      simp only [Tree.tip_leaves,mem_inter,mem_singleton]
      grind
    contradiction
  | fork X Y l r =>
    rw [Tree.fork_leaves,union_inter_distrib_right]
    rw [Tree.restrict] at t
    cases a : X.restrict A <;> cases b : Y.restrict A <;> simp [a,b] at t
    · subst U
      rw [Tree.restrict_none.mp a,empty_union,r b]
    · subst U
      rw [Tree.restrict_none.mp b,union_empty,l a]
    subst U
    rw [Tree.fork_leaves,l a,r b]

lemma dec_leaves {T : Tree} {A : Finset ℕ} {M G : Network}
    (e : Network.Decorates T G A M) (h : Target T A) : M.leaves = A := by
  obtain ⟨_,_,t,j⟩ := e
  rw [j.leaves,exact_leaves t,inter_eq_right.mpr h.2]

/-- `lem:diamond` A fresh normal network with a single reticulation and a tree-child row. -/
theorem Proof.diamond (W : Finset ℕ) :
    ∃ B : Network, B.Normal ∧ B.reticulations.card = 1 ∧ B.leaves.card = 3 ∧
      B.arcs ≠ ∅ ∧ Disjoint B.nodes W ∧ ∃ O, B.SequenceOK true O := by
  obtain ⟨σ,d⟩ := Network.move_away Network.crown.nodes W
  obtain ⟨r,l,_,_⟩ := Network.crown_size
  have h := Network.crown_tc
  have z := Network.crown_row
  refine ⟨_,(Network.crown_height.rename σ).normal (h.ren σ),?_,?_,?_,?_,
    _,z.1.rename h.1 σ,fun _ => (tc_map _ _).mpr (z.2 rfl)⟩
  · rw [Network.ren_rets,card_image_of_injective _ σ.injective,r]
  · rw [Network.ren_leaves,card_image_of_injective _ σ.injective,l]
  · exact fun m => Network.crown_size.2.2.2 (Network.ren_arcs_empty.mp m)
  rwa [Network.ren_nodes]

/-- `cor:normal` Hard instances with a single reticulation and a normal reference.
The targets can be trees on three leaves or normal networks on five leaves sharing the reticulation. -/
theorem Proof.normal_cases (n : ℕ) (E : List Pick) (hg : ValidGraph (range n) E) :
    ∃ (N : Network) (f g : Pick → Network),
      N.Normal ∧ N.reticulations.card = 1 ∧
      (∀ i ∈ darts E, Subnetwork N (f i) ∧ (f i).Tree ∧ (f i).leaves.card = 3 ∧
        Subnetwork N (g i) ∧ (g i).Normal ∧ (g i).leaves.card = 5 ∧
        (g i).reticulations = N.reticulations) ∧
      ∀ (t : Bool) (k : ℕ),
        (N.Entries (darts E) f (fun _ => false) t k ↔ Coloring (range n) (GraphAdj E) (middle k)) ∧
        (∀ m : Pick → Bool, N.Entries (darts E) g m t k ↔
          Coloring (range n) (GraphAdj E) (middle k)) := by
  obtain ⟨B,b,c,a,ne,d,O,u⟩ := Proof.diamond (tripleTree n).leaves
  obtain ⟨x,hx⟩ := b.1.1.clean.leaves
  have z : B.clean x (tripleTree n) := ⟨hx,d.mono_left (erase_subset ..)⟩
  obtain ⟨G,_,link,_,r,v,_,f,p,e⟩ := Proof.network n E hg B x b.1.1 ne z
  refine ⟨_,f,_,v b,by rw [r,c],?_,fun t k => e t ⟨O,u.1,fun _ => u.2 rfl⟩ k⟩
  intro i hi
  obtain ⟨w,j,h,m,q,y,_⟩ := p i hi
  obtain ⟨l,s,_⟩ := dart_valid hg hi
  obtain ⟨_,_,target,_,cnt⟩ := Proof.triple_size n i (mem_range.mp l) (mem_range.mp s)
  have eq := dec_leaves w target
  refine ⟨h,j,by rw [eq,cnt],m,y b,?_,q.trans r.symm⟩
  have sub := link.bottom_sub w.1.nodes
  rw [sub.leaves,card_union_of_disjoint sub.sep,card_erase_of_mem hx,a,eq,cnt]

end ExplicitCover
