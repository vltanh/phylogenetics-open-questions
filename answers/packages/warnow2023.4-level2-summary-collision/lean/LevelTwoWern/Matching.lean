module
public import LevelTwoWern.Signature
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LevelTwoWern
open Finset Filter
open scoped Classical

namespace Recovery

def twin : Fin 6 → Fin 6 := ![1,0,3,2,5,4]

lemma swap (i : Fin 6) : twin (twin i) = i := by
  fin_cases i <;> rfl

lemma diff (i : Fin 6) : twin i ≠ i := by
  fin_cases i <;> decide

lemma same_arm (i j : Fin 6) : mates i j ↔ j = i ∨ j = twin i := by
  unfold mates
  revert i j
  decide +kernel

lemma full (i : Fin 6) :
    ∃ a b c d : Fin 6, ({a,b,c,d} : Finset (Fin 6)).card = 4 ∧ forbidden a b c d ∧
      i ∉ ({a,b,c,d} : Finset (Fin 6)) ∧
      ∀ u : Fin 6, u ∈ ({a,b,c,d} : Finset (Fin 6)) ∨ u = i ∨ u = twin i := by
  unfold forbidden mates
  fin_cases i
  · exact ⟨2,5,3,4,by decide⟩
  · exact ⟨2,5,3,4,by decide⟩
  · exact ⟨0,5,1,4,by decide⟩
  · exact ⟨0,5,1,4,by decide⟩
  · exact ⟨0,3,1,2,by decide⟩
  · exact ⟨0,3,1,2,by decide⟩

lemma quartet_card (a b c d : Fin 6) :
    ({a,b,c,d} : Finset (Fin 6)).card = 4 ↔
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  revert a b c d
  decide +kernel

lemma perm_card (π : Equiv.Perm (Fin 6)) {a b c d : Fin 6}
    (h : ({a,b,c,d} : Finset (Fin 6)).card = 4) :
    ({π a,π b,π c,π d} : Finset (Fin 6)).card = 4 := by
  simpa only [quartet_card,ne_eq,π.injective.eq_iff] using h

lemma closed_pair {a b c d i : Fin 6} (h : ({a,b,c,d} : Finset (Fin 6)).card = 4)
    (e : forbidden a b c d) (out : i ∉ ({a,b,c,d} : Finset (Fin 6))) :
    twin i ∉ ({a,b,c,d} : Finset (Fin 6)) := by
  have avoid (x y : Fin 6) (m : mates x y) (ne : x ≠ y)
      (hx : i ≠ x) (hy : i ≠ y) : twin i ≠ x ∧ twin i ≠ y := by
    have r := ((same_arm x y).mp m).resolve_left (Ne.symm ne)
    subst y
    constructor
    · rintro rfl
      exact hy (swap i).symm
    · intro eq
      exact hx (by simpa only [swap] using congrArg twin eq)
  simp only [mem_insert,mem_singleton,not_or] at out ⊢
  obtain ⟨_,ac,ad,bc,bd,_⟩ := (quartet_card _ _ _ _).mp h
  obtain ⟨na,nb,nc,nd⟩ := out
  rcases e.2 with ⟨u,v⟩ | ⟨u,v⟩
  · obtain ⟨p,r⟩ := avoid a c u ac na nc
    obtain ⟨q,t⟩ := avoid b d v bd nb nd
    exact ⟨p,q,r,t⟩
  · obtain ⟨p,t⟩ := avoid a d u ad na nd
    obtain ⟨q,r⟩ := avoid b c v bc nb nc
    exact ⟨p,q,r,t⟩

def Transfers (π : Equiv.Perm (Fin 6)) (s : Fin 6) : Prop :=
  ∀ a b c d : Fin 6, ({a,b,c,d} : Finset (Fin 6)).card = 4 → forbidden a b c d →
    (twoArms (π a) (π b) (π c) (π d) ∨ s ∈ ({π a,π b,π c,π d} : Finset (Fin 6))) →
    forbidden (π a) (π b) (π c) (π d)

lemma commute (π : Equiv.Perm (Fin 6)) (s : Fin 6) (h : Transfers π s) (i : Fin 6) :
    π (twin i) = twin (π i) := by
  have good (x : Fin 6) (a1 : s ≠ π x) (a2 : s ≠ π (twin x)) :
      π (twin x) = twin (π x) := by
    obtain ⟨a,b,c,d,card,bad,out,all⟩ := full x
    have cover (y : Fin 6) : y ∈ ({π a,π b,π c,π d} : Finset (Fin 6)) ∨
        y = π x ∨ y = π (twin x) := by
      obtain ⟨z,rfl⟩ := π.surjective y
      simpa only [mem_insert,mem_singleton,π.injective.eq_iff] using all z
    have present := (cover s).resolve_right (not_or.mpr ⟨a1,a2⟩)
    have b' := h _ _ _ _ card bad (.inr present)
    have no : π x ∉ ({π a,π b,π c,π d} : Finset (Fin 6)) := by
      simpa only [mem_insert,mem_singleton,π.injective.eq_iff] using out
    exact (((cover _).resolve_left (closed_pair (perm_card π card) b' no)).resolve_left
      (diff _)).symm
  have last (x : Fin 6) (se : s = π (twin x)) : π (twin x) = twin (π x) := by
    obtain ⟨z,eq⟩ := π.surjective (twin (π x))
    by_contra ne
    have left : s ≠ π z := by rw [se,eq]; exact ne
    have right : s ≠ π (twin z) := by
      intro e
      have ex := π.injective (se.symm.trans e)
      have xe : x = z := by simpa only [swap] using congrArg twin ex
      exact diff (π x) (eq.symm.trans (congrArg π xe.symm))
    have g := good z left right
    rw [eq,swap] at g
    have tz := π.injective g
    exact left (by rw [se,← tz,swap])
  by_cases e : s = π i
  · have r := last (twin i) (by rwa [swap])
    rw [swap] at r
    simpa only [swap] using (congrArg twin r).symm
  by_cases f : s = π (twin i)
  · exact last i f
  exact good i e f

lemma pairs (π : Equiv.Perm (Fin 6)) (s : Fin 6) (h : Transfers π s) (i j : Fin 6) :
    mates i j ↔ mates (π i) (π j) := by
  rw [same_arm,same_arm,← commute π s h,π.injective.eq_iff,π.injective.eq_iff]

lemma opposite (π : Equiv.Perm (Fin 6)) (s : Fin 6) (h : Transfers π s)
    (i j : Fin 6) (ne : i.val % 2 ≠ j.val % 2) : (π i).val % 2 ≠ (π j).val % 2 := by
  have turn (u : Fin 6) : (twin u).val % 2 ≠ u.val % 2 := by fin_cases u <;> decide
  by_cases m : mates i j
  · rcases (same_arm i j).mp m with rfl|rfl
    · contradiction
    · rw [commute π s h]
      exact (turn _).symm
  have ok (x : Fin 6) : mates x (twin x) := (same_arm x _).mpr (.inr rfl)
  have d : ({i,j,twin i,twin j} : Finset (Fin 6)).card = 4 := by
    rw [quartet_card]
    have a := not_or.mp (mt (same_arm _ _).mpr m)
    refine ⟨Ne.symm a.1,(diff _).symm,?_,a.2,(diff _).symm,?_⟩
    · rintro rfl
      exact a.2 (swap _).symm
    · intro r
      exact a.1 (by simpa only [swap] using (congrArg twin r).symm)
  exact (h _ _ _ _ d ⟨ne,.inl ⟨ok _,ok _⟩⟩
    (.inl (.inr (.inl ⟨(pairs π s h _ _).mp (ok _),(pairs π s h _ _).mp (ok _)⟩)))).1

lemma parity (π : Equiv.Perm (Fin 6)) (s : Fin 6) (h : Transfers π s) (i j : Fin 6) :
    i.val % 2 = j.val % 2 ↔ (π i).val % 2 = (π j).val % 2 := by
  constructor
  · intro e
    have r : i.val % 2 ≠ (twin i).val % 2 := by fin_cases i <;> decide
    have a := opposite π s h _ _ r
    have b := opposite π s h j (twin i) (by rwa [← e])
    omega
  · exact fun eq => by_contra fun ne => opposite π s h i j ne eq

end Recovery
end LevelTwoWern
