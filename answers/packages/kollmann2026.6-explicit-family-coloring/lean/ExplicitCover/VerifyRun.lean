module

public import ExplicitCover.Defs
public import ExplicitCover.RawRows

set_option autoImplicit false

@[expose] public section

namespace ExplicitCover
open Finset Relation

namespace Raw
namespace Network
noncomputable section
open scoped Classical

variable {G H P Q B M N : Network} {r x y z : ℕ} {p : Pair} {S : List Pair}
variable {T U V : ExplicitCover.Tree} {A : Finset ℕ}
variable {e : Arc}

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

lemma cut_iff (bN : N.Binary) : N.cut p = some e ↔ N.PickAt p e := by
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
        have le := bN.degrees ((parents_unique.mp u _).mpr rfl).left
        exact Or.inr ⟨ne,by omega,hp.2,(Option.some.inj t).symm⟩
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
    rw [(cut_iff h).mpr k] at c;contradiction
  rename_i e c
  have k := (cut_iff h).mp c
  obtain ⟨m,s⟩ := contract_normal (k.loose h).toRooted (card_le_card (N.trim_below e).nodes)
  exact m.unique (k.moves h).1 s (k.moves h).2

lemma run_eq (h : N.Binary) (S : List Pair) : N.run S = N.reduce S := by
  induction S generalizing N with
  | nil => rfl
  | cons p S ih =>
    change (N.play p).run S = (N.pick p).reduce S
    rw [play_eq h,ih (h.pick p)]

lemma live_iff (h : N.Binary) : N.live S ↔ MinimalReduction N S := by
  induction S generalizing N with
  | nil =>
    rw [live,decide_eq_true_eq]
    exact ⟨minimal_empty h,fun m => m.2.2⟩
  | cons p S ih =>
    rw [live,Bool.and_eq_true,play_eq h,ih (h.pick p),Option.isSome_iff_exists]
    exact ⟨fun ⟨⟨_,e⟩,m⟩ => m.cons h ((cut_iff h).mp e).changes,
      fun m => ⟨m.first.imp (fun _ => (cut_iff h).mpr),m.tail h⟩⟩

lemma tc_iff (S : List Pair) : tcCheck S ↔ TreeChildSequence S := by
  induction S with
  | nil => simp [tcCheck,TreeChildSequence]
  | cons p S ih => simp [tcCheck,ih,TreeChildSequence]

lemma tail_iff (S : List Pair) : tailCheck S ↔ sequenceCondition S := by
  induction S with
  | nil => simp [tailCheck,sequenceCondition]
  | cons p S ih => simp [tailCheck,ih,sequenceCondition]

lemma cps_iff (X : Finset ℕ) (S : List Pair) : cpsCheck X S ↔ CPS X S := by
  simp [cpsCheck,tail_iff,CPS]

lemma passes_iff (N : Network) (t : Bool) (S : List Pair) :
    N.passes t S ↔ N.live S ∧ CPS N.leaves S ∧ (t = true → TreeChildSequence S) := by
  cases t <;> simp [passes,cps_iff,tc_iff,and_assoc]

lemma passes_binary (h : N.Binary) (t : Bool) (S : List Pair) :
    N.passes t S ↔ N.SequenceOK t S := by
  rw [passes_iff,live_iff h,SequenceOK]
  exact ⟨fun a => ⟨a.1,a.2.2⟩,fun a => ⟨a.1,a.1.1,a.2⟩⟩

end
end Network
end Raw

end ExplicitCover
