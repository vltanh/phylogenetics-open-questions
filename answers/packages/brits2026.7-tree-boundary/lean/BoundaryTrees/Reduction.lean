module

public import BoundaryTrees.NoPair

set_option autoImplicit false

@[expose] public section

namespace BoundaryTrees
noncomputable section
open Finset

variable {X : Type} [Fintype X] [DecidableEq X] {C C' : Cycle X} {D : Law}
variable {b : CycleData C} {x y z w o : X} {i j : Fin C.n} {I : Finset (Fin C.n)}
variable {H : Layout X o} {c : H.Data} {a : Finset X → Spectrum} {g h : X → Character}
variable {p q r t : Character} {s : Finset X}

lemma common_drop (d : b.active D) (m : localCriterion b.f b.A b.B)
    (u : b.back i ≠ identity) (v : b.back j ≠ identity) :
    ∃ h, b.back i h < 1 ∧ b.back j h < 1 := by
  rcases m with e|⟨p,q,r,hp,hq,hr,pq,pr,qr,e,_⟩
  · exact False.elim (u (funext fun x => d.all_unit (p := x) (by rw [e];rfl) i))
  exact ⟨q,d.nonunit hp hq hr pq pr qr e u,d.nonunit hp hq hr pq pr qr e v⟩

lemma only_one {Q : Signal X} {L : X → Spectrum} {T : Law} (m : localCriterion b.f b.A b.B)
    (d : b.active D) (k : ∀ x, positiveNormalized (L x))
    (e : ∀ g : X → Character, (∑ x, g x) = 0 → C.sparse g → Q g = b.core g * ∏ x, L x (g x))
    (t : singleTree o T Q) (l : i < j) (u : b.back i ≠ identity) (v : b.back j ≠ identity) :
    False := by
  obtain ⟨h,a,c⟩ := common_drop d m u v
  obtain ⟨x,y,z,n⟩ := Reps.existsReps C
  obtain ⟨w,f,g⟩ := C.exposed i j l
  have p : Four C x w y z := ⟨n,⟨i,f⟩,⟨j,g⟩⟩
  exact no_pair p d k e ((d.part (pre_in.mpr f) h).trans_lt a)
    ((d.part (post_in.mpr g) h).trans_lt c) (Proof.quartet o T Q t x w y z h)

/-- `thm:reduce` On a tree-valued signal every active cycle has at most one
nonidentity backbone edge, and its total spectrum satisfies the local criterion. -/
theorem Proof.reduces {X : Type} [Fintype X] [DecidableEq X] {o : X}
    (H : Layout X o) (D T : Law) (c : H.Data) (a : Finset X → Spectrum)
    (h : H.legal D c a) (m : singleTree o T (H.signal c a)) :
    ∃ k : H.Choice, ∀ i, (c i).reduced (k i) := by
  suffices j : ∀ i, ∃ k, (c i).reduced k from Classical.axiomOfChoice j
  intro i
  obtain ⟨L,u,e⟩ := Proof.isolate_cycle H D c a h i
  have s := Proof.local_test H D T c a h i m
  by_cases ex : ∃ k, (c i).back k ≠ identity
  · obtain ⟨k,n⟩ := ex
    refine ⟨k,s,fun j b => ?_⟩
    by_contra l
    rcases lt_or_gt_of_ne b with y|y
    · exact only_one s (h.2 i) u e m y l n
    exact only_one s (h.2 i) u e m y n l
  push Not at ex
  exact ⟨(H.cycle i).edge,s,fun j _ => ex j⟩

/-- `cor:strict` Even a boundary tree cannot represent an active cycle with strictly
subunit transition parameters. -/
theorem Proof.no_strict {X : Type} [Fintype X] [DecidableEq X] {o : X}
    (H : Layout X o) (D T : Law) (c : H.Data) (a : Finset X → Spectrum)
    (h : H.legal D c a) (z : D.strict = true) (i : Fin H.count) :
    ¬ singleTree o T (H.signal c a) := by
  intro t
  have n := Proof.local_test H D T c a h i t
  have eq : ∃ p, p ≠ 0 ∧ (c i).f p = 1 := by
    rcases n with l|⟨p,q,r,g,_,_,_,_,_,e,_⟩
    · exact ⟨1,char_ne,by rw [l];rfl⟩
    exact ⟨p,g,e⟩
  obtain ⟨p,u,v⟩ := eq
  have k := (H.cycle i).edge
  exact ((h.2 i).2.2.2.2 k |>.2 z p u).ne ((h.2 i).all_unit v k)

end
end BoundaryTrees
