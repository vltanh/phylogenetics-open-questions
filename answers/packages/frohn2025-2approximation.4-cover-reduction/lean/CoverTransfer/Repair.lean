module

public import CoverTransfer.RepairDefs

set_option autoImplicit false

@[expose] public section

namespace CoverTransfer

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

theorem suppressArc {S : Type} (on : Bool) (x z y : S) :
    retainedArc on x y ≤ subdivide on x z y ∧
      subdivide on x x y = retainedArc on x y := by
  constructor
  · cases on
    · exact Nat.zero_le _
    change edit x y ≤ edit x z + edit z y
    by_cases a : x = z
    · subst z
      simp [edit]
    unfold edit
    rw [ite_eq_right a]
    split <;> omega
  simp [subdivide,edit]

theorem repairFees {I S : Type} [Fintype I] (base : ℕ) (on : I → Bool)
    (x y z a : I → S) :
    originalScore base on x y ≤ repairScore base on x y z a ∧
      repairScore base on x y x x = originalScore base on x y ∧
      repairScore base on x y x a ≤ originalScore base on x y + Fintype.card I := by
  have h (i : I) := suppressArc (on i) (x i) (z i) (y i)
  refine ⟨Nat.add_le_add_left (sum_le_sum fun i _ => (h i).1.trans (Nat.le_add_right _ _)) _,?_,?_⟩
  · simp only [repairScore,originalScore,(h _).2,edit,ite_true,add_zero]
  simp only [repairScore,originalScore,(h _).2,sum_add_distrib,← Nat.add_assoc]
  apply Nat.add_le_add_left
  simpa using sum_le_sum (s := (univ : Finset I)) (f := fun i => edit (x i) (a i))
    (g := fun _ => (1:ℕ)) (fun i _ => by unfold edit; split <;> omega)

private theorem addColour {S : Type} (s a : S) (A : Finset S) :
    (insert s A).card ≤ (insert a A).card + edit s a := by
  by_cases h : s = a
  · subst a
    simp [edit]
  rw [edit,ite_eq_right h]
  exact (card_insert_le _ _).trans
    (Nat.add_le_add_right (card_le_card (subset_insert _ _)) 1)

theorem colourBudget {S : Type} (T : Pendant S) (s : S) :
    (insert s (tips T).toFinset).card ≤ edit s (topState T) + pendantCost T + 1 := by
  induction T generalizing s with
  | leaf a =>
    simp only [tips,List.toFinset_cons,List.toFinset_nil,topState,pendantCost]
    have h := addColour s a ({a} : Finset S)
    simpa [add_comm] using h
  | fork a l r ihl ihr =>
    have b := addColour s a (tips (.fork a l r)).toFinset
    apply b.trans
    rw [tips,List.toFinset_append,insert_union_distrib,topState,pendantCost]
    have q := card_union_add_card_inter (insert a (tips l).toFinset) (insert a (tips r).toFinset)
    have p : 0 < ((insert a (tips l).toFinset) ∩ (insert a (tips r).toFinset)).card :=
      card_pos.mpr ⟨a,by simp⟩
    have x := ihl a
    have y := ihr a
    omega

private theorem repaintCount {S : Type} (T : Pendant S) (s : S) :
    tips (repaint s T) = tips T ∧
    edit s (topState (repaint s T)) + pendantCost (repaint s T) +
      (tips T).count s = (tips T).length := by
  induction T with
  | leaf a =>
    by_cases h : s = a
    · simp [repaint,tips,topState,edit,pendantCost,h]
    simp [repaint,tips,topState,edit,pendantCost,h,Ne.symm h]
  | fork _ l r hl hr =>
    simp only [repaint,tips,topState,pendantCost,List.count_append,List.length_append,hl.1,hr.1,
      show edit s s = 0 by simp [edit]]
    have x := hl.2
    have y := hr.2
    simp only [topState] at x y
    exact ⟨trivial,by omega⟩

theorem paletteCharge {S : Type} [Fintype S] (T : Pendant S) (s : S) (h : exactTips T) :
    Fintype.card S - 1 ≤ edit s (topState T) + pendantCost T ∧
    exactTips (repaint s T) ∧ edit s (topState (repaint s T)) + pendantCost (repaint s T) =
      Fintype.card S - 1 := by
  have a := colourBudget T s
  have t : (tips T).toFinset = univ := by ext i; simp [h.2]
  rw [t,insert_eq_of_mem (mem_univ _),card_univ] at a
  obtain ⟨q,c⟩ := repaintCount T s
  have n := List.toFinset_card_of_nodup h.1
  rw [t,card_univ] at n
  rw [List.count_eq_one_of_mem h.1 (h.2 s)] at c
  exact ⟨by omega,by simpa only [exactTips,q] using h,by omega⟩

theorem bundleIdentity {I S : Type} [Fintype I] [Fintype S] (base : ℕ) (on : I → Bool)
    (x y z : I → S) (T : I → Pendant S) (tipsAll : ∀ i, exactTips (T i)) :
    originalScore base on x y + Fintype.card I * (Fintype.card S - 1) ≤
      bundleCost base on x y z T ∧
    bundleCost base on x y x (fun i => repaint (x i) (T i)) =
      originalScore base on x y + Fintype.card I * (Fintype.card S - 1) := by
  have a (i : I) := suppressArc (on i) (x i) (z i) (y i)
  have h (i : I) (b : S) := paletteCharge (T i) b (tipsAll i)
  have q : Fintype.card I * (Fintype.card S - 1) =
      ∑ _ : I, (Fintype.card S - 1) := by simp
  rw [q,originalScore,Nat.add_assoc,← sum_add_distrib]
  constructor
  · exact Nat.add_le_add_left (sum_le_sum fun i _ => Nat.add_le_add (a i).1 (h i (z i)).1) _
  exact congrArg (base + ·) (sum_congr rfl fun i _ => congrArg₂ (· + ·) (a i).2 (h i (x i)).2.2)

end
end CoverTransfer
