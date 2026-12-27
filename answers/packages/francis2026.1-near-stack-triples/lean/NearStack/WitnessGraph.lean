module

public import NearStack.WitnessCert

set_option autoImplicit false

@[expose] public section

namespace NearStackProof

open NearStack Finset Relation

namespace Witness

set_option maxHeartbeats 1600000

def rankFive (x : ℤ) : ℕ :=
  if 0 ≤ x then 14 else x.natAbs

def cutFive (e : Arc) : Finset ℤ :=
  if e = (-2,-4) then {-1,-3,-4} else
  if e = (-3,-4) then {-1,-2,-4} else
  if e = (-6,-8) then {-1,-2,-3,-4,-7,-8} else
  if e = (-7,-8) then {-1,-3,-5,-6,-8} else
  {e.2}

lemma orderFive : ∀ e ∈ witnessFive.arcs, rankFive e.1 < rankFive e.2 := by
  decide +kernel

lemma normalFive : witnessFive.Normal ∧ witnessFive.NoNearSiblings := by
  apply normal_cert witnessFive rankFive cutFive _ _ orderFive <;> decide +kernel

lemma leavesFive : witnessFive.leaves = {0,1,2,3,4} := by
  decide +kernel

lemma onlyFive (a b : ℤ) (h : witnessFive.ReticCherry a b) :
    (a = 2 ∨ a = 3) ∧ b = 4 := by
  refine cherry_only witnessFive (fun a b => (a = 2 ∨ a = 3) ∧ b = 4) ?_ a b h
  decide +kernel

def rankSeven (x : ℤ) : ℕ :=
  if 0 ≤ x then 14 else if x = -2 then 9 else if x = -5 then 10 else if x = -6 then 11 else
    if x = -11 then 12 else if x = -12 then 13 else x.natAbs

def cutSeven (e : Arc) : Finset ℤ :=
  if e = (-4,-6) then {-1,-2,-5,-6,-8} else
  if e = (-5,-6) then {-1,-3,-4,-6} else
  if e = (-7,-9) then {-1,-8,-9} else
  if e = (-8,-9) then {-1,-3,-7,-9} else
  if e = (-10,-12) then {-1,-2,-3,-4,-5,-6,-8,-11,-12} else
  if e = (-11,-12) then {-1,-3,-7,-8,-9,-10,-12} else
  {e.2}

lemma orderSeven : ∀ e ∈ witnessSeven.arcs, rankSeven e.1 < rankSeven e.2 := by
  decide +kernel

lemma normalSeven : witnessSeven.Normal ∧ witnessSeven.NoNearSiblings := by
  apply normal_cert witnessSeven rankSeven cutSeven _ _ orderSeven <;> decide +kernel

lemma leavesSeven : witnessSeven.leaves = {0,1,2,3,4,5,6} := by
  decide +kernel

lemma onlySeven (a b : ℤ) (h : witnessSeven.ReticCherry a b) :
    (a = 4 ∨ a = 5) ∧ b = 6 := by
  refine cherry_only witnessSeven (fun a b => (a = 4 ∨ a = 5) ∧ b = 6) ?_ a b h
  decide +kernel

lemma seven_no_cherry : ∀ a b, ¬ witnessSeven.Cherry a b := by
  apply cherry_free
  decide +kernel

lemma left_parent : witnessSeven.OtherParent 4 6 (-10) := by
  refine ⟨?_,?_,?_, -11,-12,?_,?_,?_,?_,?_,?_⟩ <;> (try unfold rel) <;> decide +kernel

lemma right_parent : witnessSeven.OtherParent 5 6 (-11) := by
  refine ⟨?_,?_,?_, -10,-12,?_,?_,?_,?_,?_,?_⟩ <;> (try unfold rel) <;> decide +kernel

lemma seven_retic (a b : ℤ) :
    witnessSeven.ReticCherry a b ↔ (a = 4 ∨ a = 5) ∧ b = 6 := by
  refine ⟨onlySeven a b,?_⟩
  rintro ⟨rfl|rfl,rfl⟩
  · exact ⟨_,left_parent⟩
  exact ⟨_,right_parent⟩

end Witness
end NearStackProof
