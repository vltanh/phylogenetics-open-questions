module

public import LevelOneCover.TreeDisplay

set_option autoImplicit false

@[expose] public section

namespace LevelOneCover
open Finset Relation

namespace Network

noncomputable section

open scoped Classical

variable {N M B H T U P Q : Network} {x y z u v w a b r : ℕ}
variable {A : Finset Arc} {Y Z K : Finset ℕ} {p : Pair} {e : Arc} {S I O : List Pair}

lemma trim_deck (hb : N.Binary) (f : N.E u x) (hx : x ∈ N.leaves) (d : Y ⊆ (N.trim (u,x)).leaves) :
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
      exact trim_leaf_drop hb f hx (sub hz)
  ext K
  rw [mem_deck sub,mem_deck (sub.trans (trim_below _ _).nodes)]
  simp only [eq]

lemma Tree.pick_deck (t : N.Tree) (p : Pair) (d : Y ⊆ (N.pick p).leaves) :
    (N.pick p).deck Y = N.deck Y := by
  rcases N.pick_cases p with e|⟨⟨u,x⟩,k⟩
  · rw [e]
  have hx : x ∈ N.leaves := by
    rcases (k.legal t.1).2 with h|h
    · exact h.1
    exact (notMem_empty _ (t.2 ▸ (mem_ret.mpr ⟨k.edge.right,h⟩))).elim
  have mv := (k.moves t.1).1
  rw [mv.leaves] at d
  exact (mv.deck_eq d).trans (trim_deck t.1 k.edge hx d)

lemma fork_cluster (h : N.Binary) (f : N.E u x) (g : N.E u y)
    (a : x ∈ N.leaves) (b : y ∈ N.leaves) (n : x ≠ y)
    (d : Y ⊆ N.leaves) (ax : x ∈ Y) (by' : y ∈ Y) : {x,y} ∈ N.deck Y := by
  refine (mem_deck (d.trans N.leaf_nodes)).mpr ⟨insert_nonempty _ _,u,?_⟩
  ext z
  rw [mem_cluster,mem_insert,mem_singleton]
  constructor
  · rintro ⟨m,p⟩
    rcases p.cases_head with e|⟨w,k,c⟩
    · exact (f.not_leaf (e.symm ▸ d m)).elim
    have w' := mem_children.mpr k
    rw [pair_children h f g n,mem_insert,mem_singleton] at w'
    rcases w' with rfl|rfl
    · exact Or.inl (leaf_stop a c).symm
    exact Or.inr (leaf_stop b c).symm
  rintro (rfl|rfl)
  · exact ⟨ax,f.desc⟩
  exact ⟨by',g.desc⟩

lemma Tree.from_pair (t : N.Tree) (n : x ≠ y) (k : {x,y} ∈ N.deck N.leaves) :
    ∃ v, N.E v x ∧ N.E v y ∧ x ∈ N.leaves ∧ y ∈ N.leaves := by
  obtain ⟨_,w,h⟩ := (mem_deck N.leaf_nodes).mp k
  have a : x ∈ N.cluster N.leaves w := by rw [h]; simp
  have b : y ∈ N.cluster N.leaves w := by rw [h]; simp
  obtain ⟨lx,px⟩ := mem_cluster.mp a
  obtain ⟨ly,py⟩ := mem_cluster.mp b
  have no : w ∉ N.leaves := fun l => n ((leaf_stop l px).symm.trans (leaf_stop l py))
  let G := (N.nodes \ N.leaves).filter (N.Reaches w)
  obtain ⟨v,hv,last⟩ := t.1.clean.farthest (A := G)
    ⟨w,mem_filter.mpr ⟨mem_sdiff.mpr ⟨starts px (N.leaf_nodes lx),no⟩,.refl⟩⟩
  obtain ⟨i,m⟩ := mem_filter.mp hv
  obtain ⟨i,l⟩ := mem_sdiff.mp i
  have pair (u) (f : N.E v u) : u = x ∨ u = y := by
    have mu : u ∈ N.leaves := by
      by_contra e
      exact last u (mem_filter.mpr ⟨mem_sdiff.mpr ⟨f.right,e⟩,m.tail f⟩) f.path
    have p : u ∈ N.cluster N.leaves w := mem_cluster.mpr ⟨mu,m.tail f⟩
    rwa [h,mem_insert,mem_singleton] at p
  obtain ⟨i,j,ne,c⟩ := out_two.mp (t.fork i l)
  have f : N.E v i := mem_children.mp (by simp [c])
  have g : N.E v j := mem_children.mp (by simp [c])
  have m := pair i f
  have o := pair j g
  exact ⟨v,by grind,by grind,lx,ly⟩

lemma Tree.changes (t : N.Tree) (p : Pair) :
    N.pick p ≠ N ↔ p.1 ≠ p.2 ∧ {p.1,p.2} ∈ N.deck N.leaves := by
  constructor
  · intro ne
    obtain ⟨_,k⟩ := (N.pick_cases p).resolve_left ne
    refine ⟨k.ne,?_⟩
    obtain ⟨u,v,fu,fv,g⟩ := k.bases
    have f := (parents_unique.mp fu _).mpr rfl
    have e := (parents_unique.mp fv _).mpr rfl
    rcases g with ⟨rfl,_⟩|⟨_,d,_⟩
    · exact fork_cluster t.1 f e k.first k.second k.ne Subset.rfl k.first k.second
    exact (notMem_empty _ (t.2 ▸ (mem_ret.mpr ⟨f.left,d⟩))).elim
  rintro ⟨n,c⟩
  obtain ⟨v,f,g,a,b⟩ := t.from_pair n c
  exact (cherry t.1 f g a b n).changes

lemma Tree.drop_iff (t : N.Tree) (k : N.pick p ≠ N) :
    (N.pick p).leaves = N.leaves.erase p.1 := by
  obtain ⟨_,e⟩ := (N.pick_cases p).resolve_left k
  ext z
  exact ⟨fun m => mem_erase.mpr ⟨fun eq => t.drop e (eq ▸ m), t.1.pick_subset p m⟩,
    fun m => t.1.pick_keep (mem_erase.mp m).2 (mem_erase.mp m).1⟩

lemma Tree.small (t : N.Tree) (e : N.leaves.card ≤ 1) : N.arcs = ∅ := by
  by_contra k
  obtain ⟨x,a,y,b,n⟩ := t.distinct k
  exact n (card_le_one.mp e x a y b)

end
end Network
end LevelOneCover
