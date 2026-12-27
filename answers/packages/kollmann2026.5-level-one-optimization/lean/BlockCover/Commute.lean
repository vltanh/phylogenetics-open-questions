module

public import BlockCover.Triple

set_option autoImplicit false

@[expose] public section

namespace BlockCover
open Finset Relation

noncomputable section
open scoped Classical
open Network
namespace Network

variable {N M B H T U P Q : Network} {x y z u v w a b r : ℕ}
variable {A Y Z K : Finset ℕ} {p q : Pair} {e : Arc} {S I O : List Pair}

def Apart (p q : Pair) : Prop :=
  p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2

lemma Apart.swap (d : Apart p q) : Apart q p :=
  ⟨d.1.symm,d.2.2.1.symm,d.2.1.symm,d.2.2.2.symm⟩

lemma Tree.after (h : N.Tree) (d : Apart p q) :
    (N.pick p).pick q ≠ N.pick p ↔ N.pick q ≠ N := by
  by_cases k : N.pick p = N
  · rw [k]
  have hp := (h.changes p).mp k
  rw [(h.pick p).changes,h.changes,h.pick_deck p Subset.rfl,h.drop_iff k]
  have ss : N.leaves.erase p.1 ⊆ N.nodes := (erase_subset _ _).trans N.leaf_nodes
  rw [mem_deck ss,mem_deck N.leaf_nodes]
  simp only [cluster_eq (erase_subset p.1 N.leaves)]
  have avoid : p.1 ∉ ({q.1,q.2} : Finset ℕ) := by simp [d.1,d.2.1]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_,?_⟩
  · rintro ⟨w,f⟩
    have a : q.1 ∈ N.cluster N.leaves w ∩ N.leaves.erase p.1 := by rw [f];simp
    have c : q.1 ∈ N.cluster N.leaves w := (mem_inter.mp a).1
    have n : p.1 ∉ N.cluster N.leaves w := by
      intro b
      have m := (mem_deck N.leaf_nodes).mpr ⟨⟨_,c⟩,w,rfl⟩
      rcases h.one.laminar N.leaf_nodes m hp.2 b (by simp) with i|i
      · have a' := i c
        simp [Ne.symm d.1,Ne.symm d.2.2.1] at a'
      have e₁ := i (show p.2 ∈ ({p.1,p.2} : Finset ℕ) by simp)
      have e₂ : p.2 ∈ N.cluster N.leaves w ∩ N.leaves.erase p.1 :=
        mem_inter.mpr ⟨e₁,mem_erase.mpr ⟨hp.1.symm,(mem_cluster.mp e₁).1⟩⟩
      simp [f,d.2.2.1,d.2.2.2] at e₂
    exact ⟨_,(inter_eq_left.mpr (show N.cluster N.leaves w ⊆ N.leaves.erase p.1 from
      fun _ e => mem_erase.mpr ⟨ne_of_mem_of_not_mem e n,(mem_cluster.mp e).1⟩)).symm.trans f⟩
  rintro ⟨w,f⟩
  rw [← f] at avoid
  exact ⟨_,(inter_eq_left.mpr (show N.cluster N.leaves w ⊆ N.leaves.erase p.1 from
    fun _ e => mem_erase.mpr ⟨ne_of_mem_of_not_mem e avoid,(mem_cluster.mp e).1⟩)).trans f⟩

lemma Tree.swap_leaves (t : N.Tree) (d : Apart p q) :
    ((N.pick p).pick q).leaves = ((N.pick q).pick p).leaves := by
  by_cases a : N.pick p ≠ N
  · by_cases b : N.pick q ≠ N
    · rw [(t.pick p).drop_iff ((t.after d).mpr b),(t.pick q).drop_iff ((t.after d.swap).mpr a),
        t.drop_iff a,t.drop_iff b,erase_right_comm]
    rw [not_ne_iff.mp (mt (t.after d).mp b),not_ne_iff.mp b]
  rw [not_ne_iff.mp (mt (t.after d.swap).mp a),not_ne_iff.mp a]

lemma Restricts.reduce_same (h : N.Restricts T) (e : N.leaves = T.leaves) (S : List Pair) :
    (N.reduce S).leaves = (T.reduce S).leaves := by
  induction S generalizing N T with
  | nil => exact e
  | cons p S ih =>
    have same : N.pick p ≠ N ↔ T.pick p ≠ T := by
      rw [h.tree.changes,h.base.changes,e,h.equal]
    have f : (N.pick p).leaves = (T.pick p).leaves := by
      by_cases ne : N.pick p ≠ N
      · rw [h.tree.drop_iff (same.mp ne),h.base.drop_iff ne,e]
      rw [not_ne_iff.mp ne,not_ne_iff.mp (mt same.mpr ne),e]
    exact ih (h.pick p f.symm.subset) f

lemma Tree.swap_tail (h : N.Tree) (d : Apart p q) (O : List Pair) :
    (N.reduce (p::q::O)).leaves = (N.reduce (q::p::O)).leaves := by
  have e := h.swap_leaves d
  have f := e.symm.subset
  apply Restricts.reduce_same _ e
  refine ⟨(h.pick p).pick q,(h.pick q).pick p,f,?_⟩
  rw [(h.pick p).pick_deck q f,h.pick_deck p (f.trans ((h.pick p).1.pick_subset q)),
    (h.pick q).pick_deck p Subset.rfl,h.pick_deck q ((h.pick q).1.pick_subset p)]

lemma Tree.bubble (h : N.Tree) (d : ∀ q ∈ I, Apart p q) (O : List Pair) :
    (N.reduce (p::(I ++ O))).leaves = (N.reduce (I ++ p::O)).leaves := by
  induction I generalizing N with
  | nil => rfl
  | cons q I ih =>
    exact (h.swap_tail (d q (by simp)) _).trans
      (ih (h.pick q) fun a e => d _ (List.mem_cons_of_mem _ e))

lemma Tree.reduce (t : N.Tree) (I : List Pair) : (N.reduce I).Tree := by
  induction I generalizing N with
  | nil => exact t
  | cons p _ ih => exact ih (t.pick p)

end Network
end
end BlockCover
