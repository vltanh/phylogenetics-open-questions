module

public import LevelOneCover.Rules
public import LevelOneCover.Gluing

set_option autoImplicit false

@[expose] public section

namespace LevelOneCover
open Finset Relation

namespace Network

noncomputable section

open scoped Classical

variable {N M B H T U P Q : Network} {x y z u v w a b r : ℕ}
variable {A : Finset Arc} {Y Z K : Finset ℕ} {p : Pair} {e : Arc} {S I O : List Pair}

lemma contract_normal {k : ℕ} (h : N.Rooted) (hk : N.nodes.card ≤ k) :
    N.Moves (contract k N) ∧ (contract k N).Stable := by
  induction k generalizing N with
  | zero =>
    have := card_pos.mpr (show N.nodes.Nonempty from ⟨_,root_mem _⟩)
    omega
  | succ k ih =>
    rw [contract]
    split
    · rename_i e
      refine ⟨.refl,fun u v c => ?_⟩
      have hu : u ∈ N.unarySet := mem_filter.mpr
        ⟨c.edge.left,out_one.mpr ⟨_,c.out⟩,c.incoming⟩
      rw [e] at hu;simp at hu
    rename_i e
    let x := N.unarySet.sup id
    have hx : x ∈ N.unarySet := by
      simpa [x] using sup_mem_of_nonempty (f := id) (ne_empty_iff_nonempty.mp e)
    obtain ⟨_,t,i⟩ := mem_filter.mp hx
    obtain ⟨y,hy⟩ := out_one.mp t
    have c : N.Can x y := ⟨hy,i⟩
    have hl := c.nodes_lt h
    obtain ⟨m,s⟩ := ih (c.rooted h) (by omega)
    simp only [show N.unarySet.sup id = x from rfl,hy,sup_singleton,id_eq]
    exact ⟨.head (c.step h) m,s⟩

lemma cut_iff : N.cut p = some e ↔ N.PickAt p e := by
  constructor
  · unfold cut
    dsimp only
    split
    · rename_i h
      obtain ⟨n,a,b,u,v⟩ := h
      refine fun t => ⟨n,a,b,_,_,u,v,?_⟩
      split at t
      · exact Or.inl ⟨‹_›,(Option.some.inj t).symm⟩
      rename_i ne
      split at t
      · rename_i hp
        exact Or.inr ⟨ne,hp.1,hp.2,(Option.some.inj t).symm⟩
      contradiction
    intro t;contradiction
  rintro ⟨n,a,b,u,v,hg,hh,h⟩
  rcases h with ⟨rfl,rfl⟩|⟨ne,d,e,rfl⟩
  · simp [cut,n,a,b,hg,hh]
  change (v,u) ∈ N.arcs at e
  simp [cut,n,a,b,hg,hh,ne,d,e]

lemma play_eq (h : N.Binary) (p : Pair) : N.play p = N.pick p := by
  rw [play]
  split
  · rename_i c
    rcases N.pick_cases p with eq|⟨e,k⟩
    · exact eq.symm
    rw [cut_iff.mpr k] at c;contradiction
  rename_i e c
  have k := cut_iff.mp c
  obtain ⟨m,s⟩ := contract_normal (k.loose h).toRooted (card_le_card (N.trim_below e).nodes)
  exact m.unique (k.moves h).1 s (k.moves h).2

lemma run_eq (h : N.Binary) (S : List Pair) : N.run S = N.reduce S := by
  induction S generalizing N with
  | nil => rfl
  | cons p S ih =>
    change (N.play p).run S = (N.pick p).reduce S
    rw [play_eq h,ih (h.pick p)]

lemma plays_iff : p ∈ N.plays ↔ ∃ e, N.PickAt p e := by
  rw [plays,mem_filter,mem_product,Option.isSome_iff_exists]
  simp only [cut_iff]
  exact and_iff_right_of_imp fun ⟨_,k⟩ => ⟨k.first,k.second⟩

lemma viable_iff (b : M.Below N) (h : N.Binary) : N.viable M ↔ N.Part M := by
  rw [viable,decide_eq_true_eq]
  constructor
  · rintro ⟨all,sub⟩
    refine ⟨b,(b.clean h.clean).rooted ?_,sub⟩
    intro v hv ne
    obtain ⟨u,hu⟩ := all v hv ne
    exact ⟨u,mem_parents.mp hu⟩
  intro a
  refine ⟨?_,a.leaves⟩
  intro v hv ne
  obtain ⟨u,f⟩ := a.reach.parent hv ne
  exact ⟨u,mem_parents.mpr f⟩


lemma thin_iff : P.thin ↔ P.OneParent := by
  rw [thin,decide_eq_true_eq]
  exact ⟨fun h _ _ z e f => card_le_one.mp (h z e.right)
    _ (mem_parents.mpr e) _ (mem_parents.mpr f),fun h _ _ => h.bound _⟩

lemma localTrees_iff (h : N.Binary) : M ∈ N.localTrees ↔ N.TreeDisplay M := by
  simp only [localTrees,mem_image,mem_filter,mem_powerset,Bool.and_eq_true,thin_iff]
  constructor
  · rintro ⟨A,⟨sub,v,k⟩,rfl⟩
    have b : Below ⟨N.root,A⟩ N := ⟨rfl,sub⟩
    have p := (viable_iff b h).mp v
    obtain ⟨m,s⟩ := contract_normal p.reach (card_le_card b.nodes)
    exact ⟨s,_,p,k,m⟩
  rintro ⟨s,P,q,o,m⟩
  obtain ⟨c,t⟩ := contract_normal q.reach (card_le_card q.below.nodes)
  refine ⟨P.arcs,⟨q.below.2,?_⟩,?_⟩
  · rw [← q.below.1];exact ⟨(viable_iff q.below h).mpr q,o⟩
  rw [← q.below.1]
  exact c.unique m t s

lemma minimal_empty_iff (h : N.Binary) (e : N.arcs = ∅) :
    CommonMinimal N T ↔ T.arcs = ∅ := by
  constructor
  · rintro ⟨S,⟨_,_,hit⟩,eff⟩
    have l := effective_len eff
    rw [e,card_empty] at l
    have z : S = [] := List.length_eq_zero_iff.mp (by omega)
    rwa [z,reduce_nil] at hit
  intro hit
  have m := minimal_empty h e
  exact ⟨[],⟨m.1,e,hit⟩,m.2.1⟩

lemma test_iff (h : N.Binary) (t : T.Binary) {k : ℕ} (n : N.arcs.card ≤ k) :
    pairTest k N T ↔ CommonMinimal N T := by
  induction k generalizing N T with
  | zero =>
    have e := card_eq_zero.mp (by omega : N.arcs.card = 0)
    simp [pairTest,e,minimal_empty_iff h e]
  | succ k ih =>
    rw [pairTest]
    split
    · rename_i e
      rw [decide_eq_true_eq,minimal_empty_iff h e]
    rename_i ne
    simp only [decide_eq_true_eq,plays_iff,play_eq h,play_eq t]
    constructor
    · rintro ⟨_,p,⟨e,a⟩,s⟩
      obtain ⟨S,⟨c,r,q⟩,u⟩ := (ih (h.pick p) (t.pick p) (by have := a.lt; omega)).mp s
      have m : MinimalReduction (N.pick p) S := ⟨c,u,r⟩
      have w := m.cons h a.changes
      exact ⟨p::S,⟨w.1,w.2.2,q⟩,w.2.1⟩
    rintro ⟨S,⟨c,r,q⟩,u⟩
    have m : MinimalReduction N S := ⟨c,u,r⟩
    refine ⟨or_iff_not_imp_left.mpr (lost_label h t m q),?_⟩
    cases S with
    | nil => exact (ne r).elim
    | cons p S =>
      obtain ⟨e,a⟩ := m.first
      have w := m.tail h
      exact ⟨_,⟨e,a⟩,(ih (h.pick p) (t.pick p) (by have := a.lt; omega)).mpr
        ⟨S,⟨w.1,w.2.2,q⟩,w.2.1⟩⟩

lemma localTest_iff (h : N.Binary) :
    N.localTest ↔ FiniteCover N := by
  rw [localTest,decide_eq_true_eq,universal_iff h]
  simp only [localTrees_iff h]
  exact forall_congr' fun _ => forall_congr' fun d =>
    (test_iff h (d.tree h).1 le_rfl).trans (survives_iff h (d.tree h).1 d.display.leaves)

end
end Network
end LevelOneCover
