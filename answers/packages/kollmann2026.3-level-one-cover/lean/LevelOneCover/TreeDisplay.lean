module

public import LevelOneCover.Clusters
public import LevelOneCover.Rules

set_option autoImplicit false

@[expose] public section

namespace LevelOneCover
open Finset Relation

namespace Network

noncomputable section

open scoped Classical

variable {N M B H T U P Q : Network} {x y z u v w a b r : ℕ}
variable {A : Finset Arc} {Y Z K : Finset ℕ} {p : Pair} {e : Arc} {S I O : List Pair}

lemma OneParent.bound (o : N.OneParent) (x : ℕ) : N.inDegree x ≤ 1 :=
  card_le_one.mpr (fun _ u _ v => o (mem_parents.mp u) (mem_parents.mp v))

lemma OneParent.moves (o : N.OneParent) (m : N.Moves M) : M.OneParent :=
  fun _ _ z f g => card_le_one.mp ((m.in_le z).trans (o.bound z))
    _ (mem_parents.mpr f) _ (mem_parents.mpr g)

lemma OneParent.no_ret (o : N.OneParent) : N.reticulations = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  have h := o.bound x
  have e := (mem_ret.mp hx).2
  omega

lemma Tree.one (t : N.Tree) : N.OneParent := by
  intro x y z f g
  have q := (binary_child t.1 f).resolve_right (by simp [t.2])
  exact (parents_unique.mp (parent_of_one q g) _).mp f

lemma TreeDisplay.display (d : N.TreeDisplay T) : N.Display T := by
  obtain ⟨s,P,h,_,m⟩ := d
  exact ⟨s,P,h,m⟩

lemma TreeDisplay.tree (d : N.TreeDisplay T) (h : N.Binary) : T.Tree := by
  refine ⟨d.display.binary h,?_⟩
  obtain ⟨_,P,_,o,m⟩ := d
  exact (OneParent.moves o m).no_ret

lemma Switching.partial (s : N.Switching A) : N.PartialSwitching A := by
  refine ⟨s.1,?_,fun v r => (s.2.2 v r).ge⟩
  rintro ⟨u,v⟩ f ne
  exact s.2.1 _ f (fun h => ne (mem_ret.mpr ⟨(E.right (N := N) f),h⟩))

lemma Switching.one (s : N.Switching A) (h : N.Binary) {u v w : ℕ}
    (f : (u,w) ∈ A) (g : (v,w) ∈ A) : u = v := by
  rcases binary_child h (s.1 f) with hz|hz
  · exact (parents_unique.mp (parent_of_one hz (s.1 g)) _).mp (s.1 f)
  have le := (s.2.2 w hz).le
  exact congrArg Prod.fst (card_le_one.mp le (u,w) (mem_filter.mpr ⟨f,rfl⟩)
    (v,w) (mem_filter.mpr ⟨g,rfl⟩))

lemma Switching.pruning (s : N.Switching A) (h : N.Binary) (d : Y ⊆ N.leaves)
    (n : Y.Nonempty) :
    N.TreeDisplay (N.prune A Y) ∧ (N.prune A Y).leaves = Y ∧
      (N.prune A Y).deck Y = N.hierarchy A Y := by
  obtain ⟨q,e⟩ := traced_part h s.partial d n
  obtain ⟨m,b⟩ := normalize q.reach (card_le_card q.below.nodes)
  have o : (N.traced A Y).OneParent :=
    fun _ _ _ f g => s.one h (traced_edge.mp f).1 (traced_edge.mp g).1
  exact ⟨⟨b,_,q,o,m⟩,m.leaves.trans e,
    (m.deck_eq (by rw [e])).trans (trace_deck s.1 d e)⟩

lemma switching_of_parent (h : N.Binary) (f : ℕ → ℕ)
    (hf : ∀ v, v ∈ N.nodes → v ≠ N.root → N.E (f v) v) :
    N.Switching (N.arcs.filter fun e => e.1 = f e.2) := by
  refine ⟨filter_subset _ _,?_,?_⟩
  · rintro ⟨u,v⟩ g ne
    change N.E u v at g
    have z := (binary_child h g).resolve_right fun r => ne (mem_ret.mp r).2
    exact mem_filter.mpr ⟨g,(parents_unique.mp
      (parent_of_one z (hf v g.right (g.nonroot h.clean))) _).mp g⟩
  intro v r
  have hv := hf v (mem_ret.mp r).1 (ret_nonroot h r)
  apply card_eq_one.mpr
  refine ⟨(f v,v),?_⟩
  ext ⟨u,w⟩
  simp only [mem_filter,mem_singleton,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨_,rfl⟩,rfl⟩; exact ⟨rfl,rfl⟩
  rintro ⟨rfl,rfl⟩; exact ⟨⟨hv,rfl⟩,rfl⟩

lemma Part.parent_rule (q : N.Part P) (o : P.OneParent) (h : N.Rooted) :
    ∃ f : ℕ → ℕ, (∀ v ∈ N.nodes, v ≠ N.root → N.E (f v) v) ∧
      N.traced (N.arcs.filter fun e => e.1 = f e.2) P.leaves = P := by
  have chooseParent : ∀ v, ∃ u, v ∈ N.nodes → v ≠ N.root →
      N.E u v ∧ (v ∈ P.nodes → P.E u v) := by
    intro v
    by_cases b : v ∈ N.nodes ∧ v ≠ N.root
    · by_cases t : v ∈ P.nodes
      · obtain ⟨u,f⟩ := q.reach.parent t (by rw [q.below.1];exact b.2)
        exact ⟨u,fun _ _ => ⟨q.below.edge f,fun _ => f⟩⟩
      obtain ⟨u,f⟩ := h.parent b.1 b.2
      exact ⟨u,fun _ _ => ⟨f,fun e => (t e).elim⟩⟩
    exact ⟨0,fun a e => (b ⟨a,e⟩).elim⟩
  choose f hf using chooseParent
  let A := N.arcs.filter fun e => e.1 = f e.2
  have ha : A ⊆ N.arcs := filter_subset _ _
  have sub : P.arcs ⊆ A := by
    rintro ⟨u,v⟩ g
    change P.E u v at g
    have z := q.below.edge g
    exact mem_filter.mpr ⟨z,o g ((hf v z.right (z.nonroot h.toClean)).2 g.right)⟩
  have back {u y} (m : ReflTransGen (arcRel A) u y) (hy : y ∈ P.nodes) : u ∈ P.nodes := by
    induction m with
    | refl => exact hy
    | @tail a b _ g ih =>
      have z : N.E a b := ha g
      have t : P.E a b := by
        rw [show a = f b from (mem_filter.mp g).2]
        exact (hf b z.right (z.nonroot h.toClean)).2 hy
      exact ih t.left
  refine ⟨f,fun v m n => (hf v m n).1,edge_ext q.below.1.symm ?_⟩
  intro u v
  rw [traced_edge]
  constructor
  · rintro ⟨a,y,hy,m⟩
    have z : N.E u v := ha a
    rw [show u = f v from (mem_filter.mp a).2]
    exact (hf v z.right (z.nonroot h.toClean)).2 (back m (P.leaf_nodes hy))
  intro g
  obtain ⟨y,hy,m⟩ := q.reach.sink g.right
  exact ⟨sub g,_,hy,ReflTransGen.mono (show P.E ≤ arcRel A from fun _ _ e => sub e) _ _ m⟩

lemma Part.switching (q : N.Part P) (o : P.OneParent) (h : N.Binary) :
    ∃ A, N.Switching A ∧ N.traced A P.leaves = P := by
  obtain ⟨f,k,e⟩ := q.parent_rule o h.rooted
  exact ⟨_,switching_of_parent h f k,e⟩

lemma TreeDisplay.displays (d : N.TreeDisplay T) (h : N.Binary) : N.Displays T := by
  refine ⟨d.tree h,d.display.leaves,?_⟩
  obtain ⟨_,P,q,o,m⟩ := d
  obtain ⟨A,s,e⟩ := q.switching o h
  refine ⟨A,s,?_⟩
  change _ = T.deck T.leaves
  rw [m.leaves,m.deck_eq Subset.rfl,← trace_deck s.1 q.leaves (by rw [e]),e]

lemma Displays.rep (d : N.Displays T) (h : N.Binary) :
    ∃ U, N.TreeDisplay U ∧ U.leaves = T.leaves ∧ U.deck T.leaves = T.deck T.leaves := by
  obtain ⟨t,e,A,s,k⟩ := d
  obtain ⟨g,m,q⟩ := s.pruning h e t.1.clean.leaves
  exact ⟨_,g,m,q.trans k⟩

lemma Binary.any_display (h : N.Binary) (d : Y ⊆ N.leaves) (n : Y.Nonempty) :
    ∃ T, N.TreeDisplay T ∧ T.leaves = Y := by
  have pick : ∀ z, ∃ u, z ∈ N.nodes → z ≠ N.root → N.E u z := by
    intro z
    by_cases k : z ∈ N.nodes ∧ z ≠ N.root
    · obtain ⟨u,p⟩ := h.parent k.1 k.2
      exact ⟨u,fun _ _ => p⟩
    exact ⟨0,fun v m => (k ⟨v,m⟩).elim⟩
  choose f hf using pick
  have s := switching_of_parent h f hf
  obtain ⟨u,e,_⟩ := s.pruning h d n
  exact ⟨_,u,e⟩

end
end Network
end LevelOneCover
