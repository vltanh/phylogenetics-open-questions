module
public import LevelTwoWern.Signature
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LevelTwoWern

namespace PositiveCuts

private structure Witness where
  t : Transfer
  u : Transfer
  mask : ℕ
  edge : Pair8

private structure Row where
  pair : Options × Options
  s : Fin 6
  witnesses : List Witness

private def color (w : Witness) (i : Fin 8) : Bool := w.mask.testBit i.val

private def rows : List Row :=
  [⟨(⟨0,2,4,3⟩, ⟨6,7,0,1⟩), 0,
    [⟨.zero,.zero,142,(1,5)⟩, ⟨.zero,.forward,46,(4,5)⟩,
     ⟨.forward,.zero,170,(4,5)⟩, ⟨.forward,.forward,58,(0,4)⟩,
     ⟨.forward,.backward,202,(1,5)⟩, ⟨.forward,.backward,234,(4,5)⟩,
     ⟨.backward,.zero,178,(1,3)⟩]⟩,
   ⟨(⟨0,2,6,3⟩, ⟨4,5,0,1⟩), 0,
    [⟨.zero,.zero,46,(1,7)⟩, ⟨.zero,.forward,142,(6,7)⟩,
     ⟨.forward,.zero,170,(6,7)⟩, ⟨.forward,.forward,202,(0,6)⟩,
     ⟨.forward,.backward,58,(1,7)⟩, ⟨.forward,.backward,186,(6,7)⟩,
     ⟨.backward,.zero,226,(1,3)⟩]⟩,
   ⟨(⟨0,4,2,5⟩, ⟨6,7,0,1⟩), 2,
    [⟨.zero,.zero,178,(1,3)⟩, ⟨.zero,.forward,58,(2,3)⟩,
     ⟨.forward,.zero,170,(2,3)⟩, ⟨.forward,.forward,46,(0,2)⟩,
     ⟨.forward,.backward,226,(1,3)⟩, ⟨.forward,.backward,234,(2,3)⟩,
     ⟨.backward,.zero,142,(1,5)⟩]⟩,
   ⟨(⟨0,4,6,5⟩, ⟨2,3,0,1⟩), 2,
    [⟨.zero,.zero,58,(1,7)⟩, ⟨.zero,.forward,178,(6,7)⟩,
     ⟨.forward,.zero,170,(6,7)⟩, ⟨.forward,.forward,226,(0,6)⟩,
     ⟨.forward,.backward,46,(1,7)⟩, ⟨.forward,.backward,174,(6,7)⟩,
     ⟨.backward,.zero,202,(1,5)⟩]⟩,
   ⟨(⟨0,6,2,7⟩, ⟨4,5,0,1⟩), 4,
    [⟨.zero,.zero,226,(1,3)⟩, ⟨.zero,.forward,202,(2,3)⟩,
     ⟨.forward,.zero,170,(2,3)⟩, ⟨.forward,.forward,142,(0,2)⟩,
     ⟨.forward,.backward,178,(1,3)⟩, ⟨.forward,.backward,186,(2,3)⟩,
     ⟨.backward,.zero,46,(1,7)⟩]⟩,
   ⟨(⟨0,6,4,7⟩, ⟨2,3,0,1⟩), 4,
    [⟨.zero,.zero,202,(1,5)⟩, ⟨.zero,.forward,226,(4,5)⟩,
     ⟨.forward,.zero,170,(4,5)⟩, ⟨.forward,.forward,178,(0,4)⟩,
     ⟨.forward,.backward,142,(1,5)⟩, ⟨.forward,.backward,174,(4,5)⟩,
     ⟨.backward,.zero,58,(1,7)⟩]⟩,
   ⟨(⟨1,3,5,2⟩, ⟨6,7,0,1⟩), 1,
    [⟨.zero,.zero,178,(0,4)⟩, ⟨.zero,.backward,226,(4,5)⟩,
     ⟨.forward,.zero,170,(4,5)⟩, ⟨.forward,.forward,42,(4,5)⟩,
     ⟨.forward,.forward,58,(0,4)⟩, ⟨.forward,.backward,202,(1,5)⟩,
     ⟨.backward,.zero,142,(0,2)⟩]⟩,
   ⟨(⟨1,3,7,2⟩, ⟨4,5,0,1⟩), 1,
    [⟨.zero,.zero,226,(0,6)⟩, ⟨.zero,.backward,178,(6,7)⟩,
     ⟨.forward,.zero,170,(6,7)⟩, ⟨.forward,.forward,138,(6,7)⟩,
     ⟨.forward,.forward,202,(0,6)⟩, ⟨.forward,.backward,58,(1,7)⟩,
     ⟨.backward,.zero,46,(0,2)⟩]⟩,
   ⟨(⟨1,5,3,4⟩, ⟨6,7,0,1⟩), 3,
    [⟨.zero,.zero,142,(0,2)⟩, ⟨.zero,.backward,202,(2,3)⟩,
     ⟨.forward,.zero,170,(2,3)⟩, ⟨.forward,.forward,42,(2,3)⟩,
     ⟨.forward,.forward,46,(0,2)⟩, ⟨.forward,.backward,226,(1,3)⟩,
     ⟨.backward,.zero,178,(0,4)⟩]⟩,
   ⟨(⟨1,5,7,4⟩, ⟨2,3,0,1⟩), 3,
    [⟨.zero,.zero,202,(0,6)⟩, ⟨.zero,.backward,142,(6,7)⟩,
     ⟨.forward,.zero,170,(6,7)⟩, ⟨.forward,.forward,162,(6,7)⟩,
     ⟨.forward,.forward,226,(0,6)⟩, ⟨.forward,.backward,46,(1,7)⟩,
     ⟨.backward,.zero,58,(0,4)⟩]⟩,
   ⟨(⟨1,7,3,6⟩, ⟨4,5,0,1⟩), 5,
    [⟨.zero,.zero,46,(0,2)⟩, ⟨.zero,.backward,58,(2,3)⟩,
     ⟨.forward,.zero,170,(2,3)⟩, ⟨.forward,.forward,138,(2,3)⟩,
     ⟨.forward,.forward,142,(0,2)⟩, ⟨.forward,.backward,178,(1,3)⟩,
     ⟨.backward,.zero,226,(0,6)⟩]⟩,
   ⟨(⟨1,7,5,6⟩, ⟨2,3,0,1⟩), 5,
    [⟨.zero,.zero,58,(0,4)⟩, ⟨.zero,.backward,46,(4,5)⟩,
     ⟨.forward,.zero,170,(4,5)⟩, ⟨.forward,.forward,162,(4,5)⟩,
     ⟨.forward,.forward,178,(0,4)⟩, ⟨.forward,.backward,142,(1,5)⟩,
     ⟨.backward,.zero,202,(0,6)⟩]⟩,
   ⟨(⟨2,3,0,1⟩, ⟨4,5,0,1⟩), 0,
    [⟨.zero,.zero,170,(6,7)⟩, ⟨.zero,.zero,234,(0,6)⟩,
     ⟨.zero,.forward,202,(0,6)⟩, ⟨.zero,.backward,58,(1,7)⟩,
     ⟨.forward,.backward,178,(6,7)⟩, ⟨.backward,.zero,46,(1,7)⟩,
     ⟨.backward,.forward,142,(6,7)⟩]⟩,
   ⟨(⟨2,3,0,1⟩, ⟨6,7,0,1⟩), 0,
    [⟨.zero,.zero,170,(4,5)⟩, ⟨.zero,.zero,186,(0,4)⟩,
     ⟨.zero,.forward,58,(0,4)⟩, ⟨.zero,.backward,202,(1,5)⟩,
     ⟨.forward,.backward,226,(4,5)⟩, ⟨.backward,.zero,142,(1,5)⟩,
     ⟨.backward,.forward,46,(4,5)⟩]⟩,
   ⟨(⟨4,5,0,1⟩, ⟨6,7,0,1⟩), 0,
    [⟨.zero,.zero,162,(1,3)⟩, ⟨.zero,.forward,46,(0,2)⟩,
     ⟨.zero,.backward,234,(2,3)⟩, ⟨.forward,.zero,142,(0,2)⟩,
     ⟨.forward,.backward,202,(2,3)⟩, ⟨.backward,.zero,186,(2,3)⟩,
     ⟨.backward,.forward,58,(2,3)⟩]⟩]

private lemma has_row :
    ∀ z ∈ casesList, ∃ r ∈ rows, z = r.pair := by
  decide +kernel

private lemma crosses (r : Row) (hr : r ∈ rows) (w : Witness) (hw : w ∈ r.witnesses) :
    CrossOnce (r.pair.1.drop w.t) (r.pair.2.drop w.u) (color w) := by
  have test : ∀ r ∈ rows, ∀ w ∈ r.witnesses, ∀ i : Fin 8, ∀ j ∈ template i,
      color w i ≠ color w j → samePair (i,j) (r.pair.1.drop w.t) ∨
        samePair (i,j) (r.pair.2.drop w.u) ∨ samePair (i,j) w.edge := by
    unfold samePair
    decide +kernel
  have unique (i j : Fin 8) (h : afterDrop (r.pair.1.drop w.t) (r.pair.2.drop w.u) i j)
      (ne : color w i ≠ color w j) : samePair (i,j) w.edge :=
    ((test r hr w hw i j h.1 ne).resolve_left h.2.1).resolve_left h.2.2
  intro x y z v g h a b
  have e := unique _ _ g a
  have f := unique _ _ h b
  simp only [samePair,Prod.ext_iff,Prod.fst_swap,Prod.snd_swap] at e f
  grind

private def covers (w : Witness) (a b c d : Fin 6) : Prop :=
  color w (port a) = color w (port b) ∧ color w (port c) = color w (port d) ∧
    color w (port a) ≠ color w (port c)

set_option synthInstance.maxSize 1024 in
private lemma available :
    ∀ r ∈ rows, ∀ a b c d : Fin 6, ({a,b,c,d} : Finset (Fin 6)).card = 4 →
      ¬ forbidden a b c d → (twoArms a b c d ∨ r.s ∈ ({a,b,c,d} : Finset (Fin 6))) →
      ∃ w ∈ r.witnesses, covers w a b c d := by
  unfold covers forbidden twoArms mates
  decide +kernel

private lemma realize {o p : Options} {a b c d : Fin 6} (w : Witness)
    (cross : CrossOnce (o.drop w.t) (p.drop w.u) (color w)) (h : covers w a b c d) :
    Shows o p a b c d := by
  obtain ⟨hab,hcd,hac⟩ := h
  cases ha : color w (port a) <;> cases hc : color w (port c)
  · exact (hac (ha.trans hc.symm)).elim
  · refine ⟨w.t,w.u,fun x => !(color w x),?_,?_,?_,?_,?_⟩
    · simp [ha]
    · simp [← hab,ha]
    · simp [hc]
    · simp [← hcd,hc]
    · intro x y z v e f g k
      exact cross x y z v e f (fun h => g (congrArg Bool.not h))
        (fun h => k (congrArg Bool.not h))
  · exact ⟨w.t,w.u,color w,ha,hab.symm.trans ha,hc,hcd.symm.trans hc,cross⟩
  · exact (hac (ha.trans hc.symm)).elim

end PositiveCuts

open PositiveCuts in
lemma positive_shows {o p : Options} (h : (o,p) ∈ casesList) :
    ∃ s : Fin 6, ∀ a b c d : Fin 6, ({a,b,c,d} : Finset (Fin 6)).card = 4 →
      ¬ forbidden a b c d → (twoArms a b c d ∨ s ∈ ({a,b,c,d} : Finset (Fin 6))) →
      Shows o p a b c d := by
  obtain ⟨r,hr,eq⟩ := has_row (o,p) h
  refine ⟨r.s,?_⟩
  intro a b c d card ok need
  obtain ⟨w,hw,cov⟩ := available r hr a b c d card ok need
  have crossing := crosses r hr w hw
  rw [← eq] at crossing
  exact realize w crossing cov

end LevelTwoWern
