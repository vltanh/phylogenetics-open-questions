module

public import ReticulateTargets.Forms

set_option autoImplicit false

@[expose] public section

namespace ReticulateTargets
open Finset Relation

namespace Network

noncomputable section

open scoped Classical

variable {N M B H : Network} {x y z u v w a b : ℕ} {e : Arc}
variable {p : Pair} {S : List Pair}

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

def live : Network → List Pair → Bool
  | N, [] => decide (N.arcs = ∅)
  | N, p::S => (N.cut p).isSome && live (N.play p) S

lemma live_iff (h : N.Binary) : N.live S ↔ MinimalReduction N S := by
  induction S generalizing N with
  | nil =>
    rw [live,decide_eq_true_eq]
    exact ⟨minimal_empty h,fun m => m.2.2⟩
  | cons p S ih =>
    rw [live,Bool.and_eq_true,play_eq h,ih (h.pick p),Option.isSome_iff_exists]
    exact ⟨fun ⟨⟨_,e⟩,m⟩ => m.cons h (cut_iff.mp e).changes,
      fun m => ⟨m.first.imp (fun _ => cut_iff.mpr),m.tail h⟩⟩

lemma plays_iff : p ∈ N.plays ↔ ∃ e, N.PickAt p e := by
  rw [plays,mem_filter,mem_product,Option.isSome_iff_exists]
  simp only [cut_iff]
  exact and_iff_right_of_imp fun ⟨_,k⟩ => ⟨k.first,k.second⟩

lemma rows_iff (h : N.Binary) {k : ℕ} (n : N.arcs.card ≤ k) :
    S ∈ rows k N ↔ MinimalReduction N S := by
  induction k generalizing N S with
  | zero =>
    have e := card_eq_zero.mp (by omega : N.arcs.card = 0)
    rw [rows,ite_eq_left e,mem_singleton]
    refine ⟨fun q => q.symm ▸ minimal_empty h e,fun m => ?_⟩
    have := effective_len m.2.1
    rw [e,card_empty] at this
    exact List.length_eq_zero_iff.mp (by omega)
  | succ k ih =>
    rw [rows]
    split
    · rename_i e
      rw [mem_singleton]
      refine ⟨fun q => q.symm ▸ minimal_empty h e,fun m => ?_⟩
      have := effective_len m.2.1
      rw [e,card_empty] at this
      exact List.length_eq_zero_iff.mp (by omega)
    rename_i ne
    simp only [mem_biUnion,mem_image,plays_iff,play_eq h]
    constructor
    · rintro ⟨p,⟨e,t⟩,L,hh,rfl⟩
      exact ((ih (h.pick p) (by have := t.lt;omega)).mp hh).cons h t.changes
    intro m
    cases S with
    | nil => exact (ne m.2.2).elim
    | cons p S =>
      obtain ⟨e,t⟩ := m.first
      exact ⟨_,⟨e,t⟩,_,(ih (h.pick p) (by have := t.lt;omega)).mpr (m.tail h),rfl⟩

lemma game_iff (h : N.Binary) : S ∈ N.game ↔ MinimalReduction N S :=
  rows_iff h le_rfl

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

lemma instances_iff (h : N.Binary) : M ∈ N.instances ↔ N.Display M := by
  simp only [instances,mem_image,mem_filter,mem_powerset]
  constructor
  · rintro ⟨A,⟨sub,v⟩,rfl⟩
    have b : Below ⟨N.root,A⟩ N := ⟨rfl,sub⟩
    have p := (viable_iff b h).mp v
    obtain ⟨m,s⟩ := contract_normal p.reach (card_le_card b.nodes)
    exact ⟨s,_,p,m⟩
  rintro ⟨s,P,q,m⟩
  obtain ⟨c,t⟩ := contract_normal q.reach (card_le_card q.below.nodes)
  refine ⟨P.arcs,⟨q.below.2,?_⟩,?_⟩
  · rw [← q.below.1];exact (viable_iff q.below h).mpr q
  rw [← q.below.1]
  exact c.unique m t s

lemma serves_iff (h : N.Binary) (m : M.Binary) (S : List Pair) (s : Bool) :
    N.serves M S s ↔ Reduced N M S s := by
  rw [serves,decide_eq_true_eq,run_eq h,run_eq m];rfl

lemma tc_iff (S : List Pair) : tcCheck S ↔ TreeChildSequence S := by
  induction S with
  | nil => simp [tcCheck,TreeChildSequence]
  | cons p S ih => simp [tcCheck,ih,TreeChildSequence]

end
end Network
end ReticulateTargets
