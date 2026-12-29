module

public import ExplicitCover.Graft
public import ExplicitCover.Singleton
public import ExplicitCover.Triples

set_option autoImplicit false

@[expose] public section

namespace ExplicitCover
open Finset Raw

/-- `lem:classes` Substituting a tree preserves reticulation vertices,
tree-child structure and normality. -/
theorem Proof.classes (B H : Network) (x : ℕ) (h : B.Link x H)
    (b : B.Binary) (g : H.Tree) :
    (B.fill x H).Binary ∧ (B.fill x H).reticulations = B.reticulations ∧
    (B.TreeChild → (B.fill x H).TreeChild) ∧ (B.Normal → (B.fill x H).Normal) := by
  exact ⟨h.binary b g.1,by rw [h.ret b g.1,g.2,union_empty],
    fun p => h.tree_child p (Network.tree_tc g),fun p => h.normal p g⟩

/-- `thm:network` The oriented-edge construction in any reducible nontrivial
upper network, with targets either retaining it or lying inside its new subtree. -/
theorem Proof.network (n : ℕ) (E : List Pick) (hg : ValidGraph (range n) E)
    (B : Network) (x : ℕ) (b : B.Binary) (ne : B.arcs ≠ ∅)
    (d : B.clean x (tripleTree n)) :
    ∃ G : Network, Network.Represents (tripleTree n) G ∧ B.Link x G ∧
      (B.fill x G).Binary ∧ (B.fill x G).reticulations = B.reticulations ∧
      (B.Normal → (B.fill x G).Normal) ∧ (B.TreeChild → (B.fill x G).TreeChild) ∧
      ∃ f : Pick → Network,
        (∀ i ∈ darts E, Network.Decorates (tripleTree n) G (triple i) (f i) ∧
          (f i).Tree ∧ Subnetwork (B.fill x G) (f i) ∧
          Subnetwork (B.fill x G) (B.fill x (f i)) ∧
          (B.fill x (f i)).reticulations = B.reticulations ∧
          (B.Normal → (B.fill x (f i)).Normal) ∧
          (B.TreeChild → (B.fill x (f i)).TreeChild)) ∧
        ∀ t : Bool, (∃ O, B.SequenceOK t O) → ∀ k : ℕ,
          ((B.fill x G).Entries (darts E) f (fun _ => false) t k ↔
           Coloring (range n) (GraphAdj E) (middle k)) ∧
          (∀ m : Pick → Bool,
            (B.fill x G).Entries (darts E) (fun i => B.fill x (f i)) m t k ↔
              Coloring (range n) (GraphAdj E) (middle k)) := by
  have valid (i) (h : i ∈ darts E) : Target (tripleTree n) (triple i) := by
    obtain ⟨l,r,_⟩ := dart_valid hg h
    exact (Proof.triple_size n i (mem_range.mp l) (mem_range.mp r)).2.2.1
  obtain ⟨G,a,j,g,_,f,z⟩ :=
    Proof.drawing _ (triple_nd n) _ d.2 (darts E) triple valid
  have h : B.Link x G := ⟨d.1,fun v m w => Classical.byContradiction fun neq =>
    disjoint_left.mp j (mem_erase.mpr ⟨neq,m⟩) w⟩
  obtain ⟨q,r,child,normal⟩ := Proof.classes B G x h b g
  have v (i) (e : i ∈ darts E) := (z i e).1
  have disp (i) (e : i ∈ darts E) := (v i e).1
  refine ⟨G,a,h,q,r,normal,child,f,fun i e => ?_,fun t w k => ?_⟩
  · have u := disp i e
    obtain ⟨_,_,m⟩ := (v i e).2
    have gt := m.tree.1
    obtain ⟨_,rr,cc,nn⟩ := Proof.classes _ _ x (h.bottom_sub u.nodes) b gt
    exact ⟨v _ e,gt,(h.below_display b g.1 u).sub q,
      (h.build_display b g.1 b.display u h.hole).sub q,rr,nn,cc⟩
  have eq (m : Pick → Bool) := (Proof.graph_tree _ _ a _ _ _ v m t k).trans
    (Proof.triple_modes n k E hg m)
  exact ⟨(Proof.inside _ _ _ h b g.1 _ _ disp t w k).trans (eq _),
    fun m => (Proof.graft _ _ _ h b g.1 ne _ _ disp m t w k).trans (eq _)⟩

end ExplicitCover
