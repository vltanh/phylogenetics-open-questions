module

public import CircularValidation.Six
public import CircularValidation.Conflict
public import CircularValidation.Framework

set_option autoImplicit false

@[expose] public section

namespace CircularValidation
noncomputable section
open Finset
open scoped Classical

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
lemma line_four : fourPoint lineTree := by
  have h : ∀ a b c e : Fin 6,
      let x := lineZ a b + lineZ c e
      let y := lineZ a c + lineZ b e
      let z := lineZ a e + lineZ b c
      max x (max y z) - max (min x y) (max (min x z) (min y z)) = 0 := by decide +kernel
  intro t _
  unfold gap lineTree
  have k := h t.a t.b t.c t.e
  dsimp only at k ⊢
  exact_mod_cast k

lemma line_tri : treeCondition lineTree := by
  have h : ∀ a b c : Fin 6, lineZ a b ≤ lineZ a c + lineZ c b := by decide +kernel
  exact ⟨line_four,fun a b c => by unfold lineTree;exact_mod_cast h a b c⟩

lemma fit_dis : isDissimilarity lineFit := by
  have h : ∀ a b, fitZ a b = fitZ b a := by decide +kernel
  have k : ∀ a, fitZ a a = 0 := by decide +kernel
  exact ⟨fun a b => by unfold lineFit; rw [h],fun a => by simp [lineFit,k]⟩

lemma fit_circ : circular lineFit := by
  have h : ∀ i j, 0 ≤ fitZ i j + fitZ (after i) (after j) - fitZ i (after j) - fitZ (after i) j ∨
      j ≤ i := by decide +kernel
  apply (Proof.circular_coordinates _ fit_dis).2.2.mpr
  rintro ⟨i,j⟩ g
  have l := (h i j).resolve_right (not_le.mpr (chord_iff.mp g))
  unfold coefficient lineFit
  apply div_nonneg _ (by norm_num)
  exact_mod_cast l

def unitZ (p : Chord 6) (x y : Fin 6) : ℤ :=
  if (p.1 < x ∧ x ≤ p.2) ↔ (p.1 < y ∧ y ≤ p.2) then 0 else 1

def reduced (p : Chord 6) :=
  ∑ x ∈ chords 6, (fitZ x.1 x.2 - lineZ x.1 x.2) * unitZ p x.1 x.2

set_option maxRecDepth 5000 in
lemma fit_dual : dualFeasible (lineFit - lineTree) := by
  have h : ∀ i j : Fin 6, 0 ≤ reduced (i,j) ∨ j ≤ i := by decide +kernel
  rintro ⟨i,j⟩ g
  have l := (h i j).resolve_right (not_le.mpr (chord_iff.mp g))
  have a (p x) : splitDistance p x = fun y => (unitZ p x y : ℝ) := by
    funext y; simp [unitZ,splitDistance]
  simp only [lineFit,lineTree,Pi.sub_apply,a]
  unfold reduced at l
  exact_mod_cast l

lemma fit_pair : product (lineFit - lineTree) lineFit = 0 := by
  have h : (∑ x ∈ chords 6, (fitZ x.1 x.2 - lineZ x.1 x.2) * fitZ x.1 x.2) = 0 := by decide +kernel
  simp only [lineFit,lineTree,product,Pi.sub_apply]
  exact_mod_cast h

lemma fit_gap : dualGap lineTree lineFit (lineFit-lineTree) = 0 := by
  have u : dualGap lineTree lineFit (lineFit-lineTree) =
      2*product (lineFit-lineTree) lineFit := by
    simp [dualGap,product,mul_sum,mul_assoc]
  rw [u,fit_pair,mul_zero]

/-- `ex:projection` A wrong order can induce a crossing in the exact nonnegative least-squares fit to a tree. -/
theorem Proof.projected_crossing :
    isDissimilarity lineTree ∧ treeCondition lineTree ∧ fitting lineTree lineFit ∧
    crossing (n := 6) (1,4) (3,5) ∧ coefficient lineFit (1,4) = 2 ∧
    coefficient lineFit (3,5) = 2 ∧ ¬ circular lineTree := by
  refine ⟨⟨?_,?_⟩,line_tri,⟨fit_circ,?_⟩,?_,?_,?_,?_⟩
  · intro i j; simp [lineTree,lineZ,abs_sub_comm (positions i),eq_comm]
  · intro i; simp [lineTree,lineZ]
  · intro v hv
    have h := dual_nn fit_dual hv lineTree
    have g := fit_gap
    rw [dual_expand] at g h
    linarith
  · unfold crossing;decide
  · norm_num [coefficient,after,lineFit,fitZ]
  · norm_num [coefficient,after,lineFit,fitZ]
  intro h
  have e := Proof.residual_test _ _ lineFit _ 0
    (show within 0 lineTree lineTree by simp [within]) h fit_dual
  rw [fit_gap,sub_zero,zero_pow (by decide : 2 ≠ 0),mul_zero] at e
  have a := entry_loss (show (0:Fin 6)<1 by decide) e
  norm_num [lineTree,lineZ,positions,lineFit,fitZ] at a

end
end CircularValidation
