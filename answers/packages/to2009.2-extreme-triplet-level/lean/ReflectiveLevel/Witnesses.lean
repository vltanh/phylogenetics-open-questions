module

public import ReflectiveLevel.Design
public import ReflectiveLevel.Masks
public import ReflectiveLevel.Export

set_option autoImplicit false

@[expose] public section

namespace ReflectiveLevel

open Finset Relation

namespace Gap

def reflector : Design 15 3 where
  root := 11
  p := fun i => [10,7,8,5,14,11,9,6,12,5,9,11,6,7,8][i.val]'i.isLt
  q := fun i => [10,7,8,5,14,11,9,6,12,5,13,11,11,7,13][i.val]'i.isLt
  age := fun i => [7,5,6,2,7,1,3,4,5,2,6,0,4,5,6][i.val]'i.isLt
  fst := fun i => [0,1,2,3,4,3,7,1,2,6,0,5,8,10,4][i.val]'i.isLt
  snd := fun i => [0,1,2,3,4,9,12,13,14,10,0,12,8,14,4][i.val]'i.isLt
  name := fun i => [0,1,2,3,4][i.val]'i.isLt
  site := fun i => [10,12,14][i.val]'i.isLt
  slot := fun i => [0,0,0,0,0,0,0,0,0,0,0,0,1,0,2][i.val]'i.isLt

lemma reflector_valid : reflector.valid := by decide +kernel

def container : Design 13 2 where
  root := 5
  p := fun i => [10,8,11,6,12,5,5,6,7,5,7,9,10][i.val]'i.isLt
  q := fun i => [10,8,11,6,12,5,5,6,7,8,7,9,11][i.val]'i.isLt
  age := fun i => [4,4,6,2,7,0,1,2,3,4,3,5,6][i.val]'i.isLt
  fst := fun i => [0,1,2,3,4,6,3,8,1,11,0,2,4][i.val]'i.isLt
  snd := fun i => [0,1,2,3,4,9,7,10,9,11,12,12,4][i.val]'i.isLt
  name := fun i => [0,1,2,3,4][i.val]'i.isLt
  site := fun i => [9,12][i.val]'i.isLt
  slot := fun i => [0,0,0,0,0,0,0,0,0,0,0,0,1][i.val]'i.isLt

lemma container_valid : container.valid := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
lemma reflective_check :
    ∀ a b c, reflector.test a b c = accepted a b c := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
lemma containing_check :
    ∀ a b c, container.test a b c =
      (accepted a b c || decide (((a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) ∧ c = 4)) := by
  decide +kernel

end Gap

namespace Gap

lemma reflected : Shown reflector.Arc reflector.name = Gap := by
  funext i j l
  exact propext (by rw [← reflector_valid.test_iff,reflective_check,mask_iff])

lemma extra (a b c) : Shown container.Arc container.name a b c ↔
    Gap a b c ∨ (((a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) ∧ c = 4) := by
  rw [← container_valid.test_iff,containing_check,mask_iff,Bool.or_eq_true,decide_eq_true_eq]

lemma reflects : ReflectCap Gap 3 := by
  obtain ⟨n,N,b,c,_,p⟩ := realize reflector_valid.graph (cap_of_mass reflector_valid.cost)
  exact ⟨n,N,b,c,p.trans reflected⟩

lemma contains : ConsistentCap Gap 2 := by
  obtain ⟨n,N,b,c,_,p⟩ := realize container_valid.graph (cap_of_mass container_valid.cost)
  refine ⟨n,N,b,c,?_⟩
  rw [p]
  exact fun i j l h => (extra i j l).mpr (.inl h)

end Gap

end ReflectiveLevel
