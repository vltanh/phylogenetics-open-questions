module

public import ReticulateTargets.Transfer

set_option autoImplicit false

@[expose] public section

namespace ReticulateTargets
open Finset Relation

noncomputable section

open scoped Classical

open Network

variable {B H T U : Network} {x y z : ℕ} {p : Pair} {e : Arc} {S I O : List Pair}

lemma Network.Link.display (h : B.Link x H) (a : B.Display T) (b : H.Display U)
    (m : x ∈ T.leaves) : T.Link x U := (h.top_sub a.nodes m).bottom_sub b.nodes

lemma Network.Link.project (h : B.Link x H) (a : B.Display T) (m : x ∉ T.leaves) :
    Disjoint T.leaves H.leaves := by
  apply h.sep.mono_left
  intro t ht
  exact mem_erase.mpr ⟨fun e => m (e ▸ ht),a.leaves ht⟩

lemma Factor.skip_ok (k : Factor B x H S I O) (h : B.Link x H)
    (hb : B.Binary) (hh : H.Binary) (a : B.Display T) (m : x ∉ T.leaves)
    (s : Bool) : Reduced (B.fill x H) T S s ↔ Reduced B T O s := by
  have ht := a.binary hb
  have d := h.project a m
  have wr := (k.full hb hh h).2
  have wy := (k.rows hb hh).1.winner hh
  rw [Reduced,Reduced,k.skip h hb hh ht m d]
  refine and_congr_right fun he => ?_
  have v := ht.reduce_subset O (show (T.reduce O).root ∈ (T.reduce O).leaves by
    rw [empty_leaves he];simp)
  have fix : Equiv.swap x (wins H I) (T.reduce O).root = (T.reduce O).root :=
    Equiv.swap_apply_of_ne_of_ne (fun e => m (e ▸ v))
      (fun e => disjoint_left.mp d v (e.symm ▸ wy))
  rw [show ((B.fill x H).reduce S).root = _ from wr]
  exact imp_congr_right fun _ => by
    rw [← fix,(Equiv.swap x (wins H I)).injective.eq_iff,fix]
    rfl

lemma Factor.only_ok (k : Factor B x H S I O) (h : B.Link x H)
    (hb : B.Binary) (hh : H.Binary) (a : H.Display U) (s : Bool) :
    Reduced (B.fill x H) U S s ↔
      Reduced H U I s ∧ (s = true → wins B O = x) := by
  have hu := a.binary hh
  have d := h.sep.mono_right a.leaves
  have wr := (k.full hb hh h).2
  have wy := (k.rows hb hh).1.winner hh
  have wt := (k.rows hb hh).2.winner hb
  rw [Reduced,Reduced,k.only h hb hh hu d]
  rw [show ((B.fill x H).reduce S).root = _ from wr]
  by_cases eq : wins B O = x
  · rw [eq,Equiv.swap_apply_left,and_iff_left (fun _ => rfl)]
    rfl
  have ns := disjoint_left.mp h.sep (mem_erase.mpr ⟨eq,wt⟩)
  rw [Equiv.swap_apply_of_ne_of_ne eq (show wins B O ≠ wins H I from
    fun f => ns (f.symm ▸ wy))]
  cases s with
  | false => simp
  | true =>
    simp only [true_implies,eq,and_false,iff_false]
    rintro ⟨he,hw⟩
    apply ns
    rw [hw]
    apply a.leaves
    apply hu.reduce_subset I
    rw [empty_leaves he];simp

lemma Factor.both_ok (k : Factor B x H S I O) (h : B.Link x H)
    (hb : B.Binary) (hh : H.Binary) (a : B.Display T) (b : H.Display U)
    (m : x ∈ T.leaves) (n : T.arcs ≠ ∅) (s : Bool) :
    Reduced (B.fill x H) (T.fill x U) S s ↔
      Reduced B T O s ∧ Reduced H U I true := by
  have ht := a.binary hb
  have hu := b.binary hh
  have eq := k.both h hb hh ht hu (h.display a b m) (h.sep.mono_right b.leaves)
    (h.sep.mono_left (erase_subset_erase _ a.leaves)) n
  cases s with
  | false =>
    simp only [ends_ordinary,ends_survival,eq]
    exact ⟨fun ⟨_,hi,t,ho,_⟩ => ⟨⟨t,ho⟩,hi⟩,fun ⟨⟨t,ho⟩,hi⟩ => ⟨_,hi,t,ho,rfl⟩⟩
  | true =>
    rw [ends_survival,eq,ends_survival,ends_survival,(k.full hb hh h).2]
    simp only [Equiv.apply_eq_iff_eq,exists_eq_right,and_comm]

lemma Reduced.weaker {s : Bool} (h : Reduced B T S s) : Reduced B T S false :=
  ⟨h.1,by simp⟩

lemma reduce_tip (x : ℕ) (S : List Pair) : (tip x).reduce S = tip x := by
  induction S with
  | nil => rfl
  | cons p S ih =>
    rw [reduce_cons,pick_noop,ih]
    simp only [tip_leaves,mem_singleton]
    grind

lemma reduced_tip (s : Bool) : Reduced B (tip x) S s ↔ (s = true → wins B S = x) := by
  rw [Reduced,reduce_tip,and_iff_right (show (tip x).arcs = ∅ from rfl)]
  rfl

lemma empty_from_leaf (he : T.arcs = ∅) (m : x ∈ T.leaves) : T = tip x :=
  ext (empty_root he m) he

end
end ReticulateTargets
