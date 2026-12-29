module

public import LevelOneCover.Twins

set_option autoImplicit false

@[expose] public section

namespace LevelOneCover
open Finset Relation

namespace Network

noncomputable section

open scoped Classical

variable {N M B H T U P Q : Network} {x y z u v w a r : ℕ}
variable {A : Finset Arc} {Y Z K : Finset ℕ} {p : Pair} {e : Arc} {S I O : List Pair}

variable {b : Bool}

lemma Phylo.trim_deck (hb : N.Phylo) (f : N.E u x) (hx : x ∈ N.leaves) (d : Y ⊆ (N.trim (u,x)).leaves) :
    (N.trim (u,x)).deck Y = N.deck Y := by
  have sub := (d.trans (leaf_nodes _))
  have eq (v) : (N.trim (u,x)).cluster Y v = N.cluster Y v := by
    ext z
    rw [mem_cluster,mem_cluster]
    refine and_congr_right fun hz => ?_
    constructor
    · exact ReflTransGen.mono (show (N.trim (u,x)).E ≤ N.E from
        fun _ _ f => (trim_edge.mp f).2) _ _
    intro h
    induction h using ReflTransGen.head_induction_on with
    | refl => exact .refl
    | @head a b f t ih =>
      apply ReflTransGen.head _ ih
      refine trim_edge.mpr ⟨?_,f⟩
      rintro ⟨rfl,rfl⟩
      have : b = z := leaf_stop hx t
      subst z
      exact hb.leaf_drop f hx (sub hz)
  ext K
  rw [mem_deck sub,mem_deck (sub.trans (trim_below _ _).nodes)]
  simp only [eq]

lemma Phylo.pick_deck (h : N.Phylo) (d : N.OneParent) (s : Y ⊆ (advance b N p).leaves) :
    (advance b N p).deck Y = N.deck Y := by
  rcases advance_cases (b := b) N p with eq|⟨e,k⟩
  · rw [eq]
  have a := k.legal.2.resolve_right (fun t => by have := d.bound e.2;omega)
  have m := (k.moves h).1
  rw [m.leaves] at s
  exact (m.deck_eq s).trans (h.trim_deck k.edge a.1 s)

structure Current (T : Network) (Y : Finset ℕ) (U : Network) : Prop where
  phylo : U.Phylo
  tree : U.OneParent
  leaves : U.leaves = Y
  mask : Y ⊆ T.leaves
  clusters : U.deck Y = T.deck Y

lemma Current.start (h : N.Phylo) (d : N.TreeDisplay T) : Current T T.leaves T := by
  refine ⟨h.display d.display,?_,rfl,Subset.rfl,rfl⟩
  obtain ⟨_,_,_,k,m⟩ := d
  exact k.moves m

lemma Current.exposed (c : Current T Y U) :
    Exposed (T.deck T.leaves) Y p ↔ U.Together p := by
  unfold Exposed Together
  rw [c.leaves,c.clusters]
  refine and_congr_right fun _ => and_congr_right fun x => and_congr_right fun y => ?_
  constructor
  · intro f C m n
    obtain ⟨q,u,rfl⟩ := (mem_deck (c.mask.trans T.leaf_nodes)).mp m
    obtain ⟨z,t⟩ := q
    obtain ⟨l,a⟩ := mem_cluster.mp t
    rw [cluster_eq c.mask] at n ⊢
    simpa only [mem_inter,x,y,and_true] using f _ (cluster_deck Subset.rfl a (c.mask l)) n
  intro f C m n
  obtain ⟨_,u,rfl⟩ := (mem_deck T.leaf_nodes).mp m
  rw [←cluster_eq c.mask] at n
  have q := card_pos.mp (show 0 < (T.cluster Y u).card by omega)
  have z := f _ ((mem_deck (c.mask.trans T.leaf_nodes)).mpr ⟨q,u,rfl⟩) n
  rw [cluster_eq c.mask] at z
  simpa only [mem_inter,x,y,and_true] using z

lemma Current.marked (c : Current T Y U) (b : Bool) (p : Pair) :
    (advance b U p).leaves = T.mark Y p := by
  unfold mark
  by_cases e : Exposed (T.hierarchy T.arcs T.leaves) Y p
  · rw [ite_eq_left e]
    obtain ⟨_,a⟩ := (c.phylo.together (b := b) c.tree).mp (c.exposed.mp e)
    rw [c.phylo.drops c.tree a,c.leaves]
  rw [ite_eq_right e]
  have q := (advance_cases (b := b) U p).resolve_right
    (fun a => e (c.exposed.mpr ((c.phylo.together c.tree).mpr a)))
  rw [q,c.leaves]

lemma Current.step (c : Current T Y U) (b : Bool) (p : Pair) :
    Current T (T.mark Y p) (advance b U p) := by
  have sub : T.mark Y p ⊆ (advance b U p).leaves := (c.marked b p).symm.subset
  have q := sub.trans (c.phylo.sub b p)
  have s := q.trans c.leaves.subset
  refine ⟨c.phylo.play b p,c.phylo.one_pick c.tree b p,c.marked b p,s.trans c.mask,?_⟩
  exact (c.phylo.pick_deck c.tree sub).trans
    (deck_restrict (c.leaves.symm.subset.trans U.leaf_nodes) (c.mask.trans T.leaf_nodes) s c.clusters)

lemma Current.done (c : Current T Y U) : U.arcs = ∅ ↔ Y.card = 1 := by
  rw [←c.leaves]
  exact ⟨fun e => by rw [empty_leaves e,card_singleton],fun e => c.phylo.small c.tree e.le⟩

end
end Network
end LevelOneCover
