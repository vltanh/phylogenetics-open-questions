module

public import ReticulateTargets.Cycles

set_option autoImplicit false

@[expose] public section

namespace ReticulateTargets
open Finset Relation

namespace Network

noncomputable section

open scoped Classical

variable {N M B H : Network} {x y z u v w a b : ℕ} {e : Arc}

structure Region (B N : Network) (Q : ℕ → Prop) : Prop where
  from_cycle : ∀ ⦃x y⦄, (x,y) ∈ cycleArcs B → Q x ∧ Q y
  within : ∀ ⦃x y⦄, (x,y) ∈ cycleArcs N → Q x ∨ Q y → (x,y) ∈ cycleArcs B
  sub : B.arcs ⊆ N.arcs
  ret : ∀ ⦃x⦄, x ∈ N.reticulations → Q x → x ∈ B.reticulations
  up : ∀ ⦃x⦄, x ∈ B.reticulations → x ∈ N.reticulations ∧ Q x

variable {Q : ℕ → Prop}

lemma Region.path (h : B.Region N Q) (p : TransGen (undirected (cycleArcs N)) x y)
    (q : Q x) : TransGen (undirected (cycleArcs B)) x y ∧ Q y := by
  have step {a b} (e : undirected (cycleArcs N) a b) (u : Q a) :
      undirected (cycleArcs B) a b ∧ Q b := by
    rcases e with e|e
    · have w := h.within e (Or.inl u)
      exact ⟨Or.inl w,(h.from_cycle w).2⟩
    have w := h.within e (Or.inr u)
    exact ⟨Or.inr w,(h.from_cycle w).1⟩
  induction p with
  | single e =>
    obtain ⟨f,k⟩ := step e q
    exact ⟨.single f,k⟩
  | tail _ e ih =>
    obtain ⟨f,k⟩ := step e ih.2
    exact ⟨ih.1.tail f,k⟩

lemma Region.chain (h : B.Region N Q) {L : List ℕ} (p : L.IsChain (arcRel (cycleArcs N)))
    (he : L.head? = some x) (hl : L.getLast? = some y) (q : Q x) :
    L.IsChain (arcRel (cycleArcs B)) ∧ Q y := by
  induction L generalizing x with
  | nil => simp at he
  | cons a L ih =>
    have eq : a = x := Option.some.inj he
    subst a
    cases L with
    | nil =>
      have f : x = y := Option.some.inj hl
      simp [← f,q]
    | cons b L =>
      rw [List.isChain_cons_cons] at p ⊢
      have t := h.within p.1 (Or.inl q)
      have m := ih p.2 rfl hl (h.from_cycle t).2
      exact ⟨⟨t,m.1⟩,m.2⟩

lemma Region.filter (h : B.Region N Q) (q : Q x) :
    ((cycleArcs N).filter fun e => e.1 = x) = ((cycleArcs B).filter fun e => e.1 = x) := by
  ext ⟨u,v⟩
  rw [mem_filter,mem_filter]
  exact ⟨fun ⟨e,eq⟩ => ⟨h.within e (Or.inl ((show u = x from eq).symm ▸ q)),eq⟩,
    fun ⟨e,eq⟩ => ⟨cycle_mono h.sub e,eq⟩⟩

lemma Region.level (h : B.Region N Q) (hb : B.Binary) (hn : LevelOne N) : LevelOne B := by
  refine ⟨hb,fun a ha b h' ne p => hn.2 _ (h.up ha).1 _ (h.up h').1 ne ?_⟩
  exact TransGen.mono (show undirected (cycleArcs B) ≤ undirected (cycleArcs N) from
    fun _ _ t => t.imp (fun e => cycle_mono h.sub e) (fun e => cycle_mono h.sub e)) _ _ p

lemma Region.short (h : B.Region N Q) (hn : ShortArms N) : ShortArms B := by
  intro a b r c p he hl hd hch
  have q : Q a := by
    obtain ⟨⟨u,v⟩,hu⟩ := card_pos.mp (show 0 <
      ((cycleArcs B).filter fun e => e.1 = a).card by omega)
    obtain ⟨e,eq⟩ := mem_filter.mp hu
    exact eq ▸ (h.from_cycle e).1
  rw [← h.filter q] at c
  exact hn a b (h.up r).1 c p he hl hd
    (hch.imp fun _ _ e => cycle_mono h.sub e)

lemma Region.combine_level (f : B.Region N Q) (g : H.Region N (fun a => ¬Q a))
    (h : N.Binary) (b : LevelOne B) (k : LevelOne H) : LevelOne N := by
  refine ⟨h,?_⟩
  intro a ha d hd ne p
  by_cases q : Q a
  · have v := f.path p q
    exact b.2 _ (f.ret ha q) _ (f.ret hd v.2) ne v.1
  have v := g.path p q
  exact k.2 _ (g.ret ha q) _ (g.ret hd v.2) ne v.1

lemma Region.combine_short (f : B.Region N Q) (g : H.Region N (fun a => ¬Q a))
    (b : ShortArms B) (k : ShortArms H) : ShortArms N := by
  intro a d r c p he hl hd hch
  by_cases q : Q a
  · have v := f.chain hch he hl q
    rw [f.filter q] at c
    exact b a d (f.ret r v.2) c p he hl hd v.1
  have v := g.chain hch he hl q
  rw [g.filter q] at c
  exact k a d (g.ret r v.2) c p he hl hd v.1

lemma Link.regions (l : B.Link H.root H) (b : B.Binary) (k : H.Binary) :
    H.Region (B.fill H.root H) (· ∈ H.nodes) ∧ B.Region (B.fill H.root H) (· ∉ H.nodes) := by
  have p {x y} (e : (x,y) ∈ cycleArcs H) : x ∈ H.nodes ∧ y ∈ H.nodes := by
    have t : H.E x y := (mem_cycle.mp e).1
    exact ⟨t.left,t.right⟩
  have q {x y} (e : (x,y) ∈ cycleArcs B) : x ∉ H.nodes ∧ y ∉ H.nodes := by
    have t : B.E x y := (mem_cycle.mp e).1
    refine ⟨l.free t,l.above t.right fun eq => (mem_cycle.mp e).2 (leaf_bridge b t ?_)⟩
    exact eq.symm ▸ l.hole
  have r {x} (e : x ∈ B.reticulations) : x ∉ H.nodes := by
    obtain ⟨ha,hi⟩ := mem_ret.mp e
    refine l.above ha fun eq => ?_
    subst x
    have := b.loose.leaf _ l.hole
    omega
  constructor
  · refine ⟨fun _ _ => p,?_,l.bot_in,?_,?_⟩
    · intro x y t m
      rw [l.cycle b k,mem_union] at t
      exact t.resolve_left fun f => m.elim (q f).1 (q f).2
    · intro x t m
      rw [l.ret b k,mem_union] at t
      exact t.resolve_left fun f => r f m
    intro x t
    rw [l.ret b k]
    exact ⟨mem_union_right _ t,(mem_ret.mp t).1⟩
  refine ⟨fun _ _ => q,?_,l.top_in,?_,?_⟩
  · intro x y t m
    rw [l.cycle b k,mem_union] at t
    exact t.resolve_right fun f => m.elim (fun s => s (p f).1) (fun s => s (p f).2)
  · intro x t m
    rw [l.ret b k,mem_union] at t
    exact t.resolve_right fun f => m (mem_ret.mp f).1
  intro x t
  rw [l.ret b k]
  exact ⟨mem_union_left _ t,r t⟩

lemma Link.short_iff (l : B.Link H.root H) (b : B.Binary) (k : H.Binary) :
    ShortArms (B.fill H.root H) ↔ ShortArms B ∧ ShortArms H := by
  obtain ⟨a,c⟩ := l.regions b k
  exact ⟨fun h => ⟨c.short h,a.short h⟩,fun h => a.combine_short c h.2 h.1⟩

lemma Link.level_iff (l : B.Link H.root H) (b : B.Binary) (k : H.Binary) :
    LevelOne (B.fill H.root H) ↔ LevelOne B ∧ LevelOne H := by
  obtain ⟨a,c⟩ := l.regions b k
  exact ⟨fun h => ⟨c.level b h,a.level k h⟩,fun h =>
    a.combine_level c (l.binary b k) h.2 h.1⟩

def Atom (N : Network) : Prop := ∀ e, Bridge N e → e.2 ∈ N.leaves

lemma atom_or_split (h : LevelOne N) : N.Atom ∨
    ∃ B H, N = B.fill H.root H ∧ B.Link H.root H ∧ LevelOne B ∧ LevelOne H ∧
      B.arcs ≠ ∅ ∧ H.arcs ≠ ∅ := by
  by_cases a : N.Atom
  · exact Or.inl a
  right
  unfold Atom at a
  push Not at a
  obtain ⟨⟨x,y⟩,b,n⟩ := a
  have f : N.E x y := b.1
  have g := (bridge_iff h.1 f).mp b
  have l := g.link h.1.clean f
  have hb := g.crown_binary h.1 f
  have hh := g.branch_binary h.1 f n
  have d := (l.level_iff hb hh).mp (by rw [branch_fill];exact h)
  refine ⟨_,_,(N.branch_fill y).symm,l,d.1,d.2,?_,?_⟩
  · exact ne_empty_iff_nonempty.mpr ⟨_,crown_edge.mpr ⟨f,h.1.clean.no_back f⟩⟩
  intro he
  have hy : y ∈ (N.branch y).leaves := by rw [empty_leaves he];exact mem_singleton_self _
  have h₀ := (mem_leaf.mp hy).2
  rw [branch_out (y := y) (a := y) .refl] at h₀
  exact n (mem_leaf.mpr ⟨f.right,h₀⟩)

lemma level_induction {P : Network → Prop} (h : LevelOne N)
    (base : ∀ N, LevelOne N → N.Atom → P N)
    (split : ∀ B H : Network, B.Link H.root H → LevelOne B → LevelOne H →
      B.arcs ≠ ∅ → H.arcs ≠ ∅ → P B → P H → P (B.fill H.root H)) : P N := by
  induction N using (measure fun A : Network => A.arcs.card).wf.induction with
  | h N ih =>
    rcases atom_or_split h with a|⟨B,H,rfl,l,b,k,m,n⟩
    · exact base N h a
    have less := l.less m n
    exact split B H l b k m n (ih B less.1 b) (ih H less.2 k)

end
end Network
end ReticulateTargets
