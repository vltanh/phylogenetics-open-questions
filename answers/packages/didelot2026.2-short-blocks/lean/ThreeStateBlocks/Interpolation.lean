module

public import ThreeStateBlocks.Fork

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset
open scoped Matrix

namespace ThreeStateBlocks

variable {K : Type*} [Field K]

omit [Field K] in
lemma nonconstantAt (p : Vec K 3) (hp : nonconstant p) (i j k : Fin 3)
    (all : ∀ l, l = i ∨ l = j ∨ l = k) : p i ≠ p j ∨ p i ≠ p k := by
  by_contra! he
  have const (l : Fin 3) : p i = p l := by
    rcases all l with rfl|rfl|rfl
    · rfl
    · exact he.1
    · exact he.2
  obtain ⟨r,s,h⟩ := hp
  exact h ((const r).symm.trans (const s))

omit [Field K] in
lemma isolate (p q : Vec K 3) (hp : nonconstant p) (hq : nonconstant q)
    (hd : identifyPair p q) (i : Fin 3) :
    ∃ j k, p i ≠ p j ∧ q i ≠ q k ∧ ∀ l, l = i ∨ l = j ∨ l = k := by
  obtain ⟨j,k,ij,ik,all⟩ : ∃ j k, i ≠ j ∧ i ≠ k ∧ ∀ l, l = i ∨ l = j ∨ l = k := by
    fin_cases i <;> decide
  have hp' := nonconstantAt p hp i j k all
  have hq' := nonconstantAt q hq i j k all
  have all' (l : Fin 3) : l = i ∨ l = k ∨ l = j := by
    rw [or_comm (a := l = k)]
    exact all l
  by_cases h : p i = p j
  · exact ⟨k,j,hp'.resolve_left (not_not.mpr h),fun e => ij (hd _ _ h e),all'⟩
  by_cases e : q i = q k
  · exact ⟨k,j,fun f => ik (hd _ _ f e),hq'.resolve_right (not_not.mpr e),all'⟩
  exact ⟨j,k,h,e,all⟩

/-- `lem:interpolate` Bilinear interpolation isolates each conditional mean pair. -/
theorem independentMoments (P : Mat K 3) (p : Vec K 3) (hp : nonconstant p)
    (hq : nonconstant (P.mulVec p)) (hd : identifyPair p (P.mulVec p)) :
    LinearIndependent K (moments2 P p) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g h i
  obtain ⟨j,k,hj,hk,all⟩ := isolate p (P.mulVec p) hp hq hd i
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  have e2 := congrFun h 2
  have e3 := congrFun h 3
  have hz : ∑ l, g l * (p l - p j) * (P.mulVec p l - P.mulVec p k) = 0 := by
    simp [Fin.sum_univ_three, moments2] at e0 e1 e2 e3 ⊢
    linear_combination e3 - P.mulVec p k * e1 - p j * e2 + p j * P.mulVec p k * e0
  rw [sum_eq_single_of_mem i (mem_univ _) (by
    intro l _ hl
    rcases (all l).resolve_left hl with rfl|rfl <;> simp)] at hz
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hk))).resolve_right
    (sub_ne_zero.mpr hj)

lemma nonconstantStep (P : Mat K 3) (p : Vec K 3) (hP : unitRows P)
    (he : P.det ≠ 0) (hp : nonconstant p) : nonconstant (P.mulVec p) := by
  by_contra h
  unfold nonconstant at h
  push Not at h
  have same : P.mulVec p = P.mulVec (fun _ => P.mulVec p 0) := by
    funext i
    rw [h i 0]
    conv => rhs; unfold Matrix.mulVec dotProduct; rw [← sum_mul, hP, one_mul]
    rfl
  have ec := Matrix.mulVec_injective_of_det_ne_zero he same
  obtain ⟨i,j,hij⟩ := hp
  exact hij ((congrFun ec i).trans (congrFun ec j).symm)

omit [Field K] in
lemma injNonconstant (p : Vec K 3) (hp : Function.Injective p) : nonconstant p :=
  ⟨0,1,hp.ne (by decide)⟩

/-- `lem:interpolate` Nonsingular kernels preserve the variation required for interpolation. -/
theorem independentDistinct (P : Mat K 3) (p : Vec K 3) (hP : unitRows P)
    (he : P.det ≠ 0) (hp : Function.Injective p) :
    LinearIndependent K (moments2 P p) :=
  independentMoments P p (injNonconstant p hp)
    (nonconstantStep P p hP he (injNonconstant p hp)) (fun _ _ h _ => hp h)

lemma meanDensity {n : ℕ} (P : Mat K n) (p : Vec K n) (hP : unitRows P)
    (i : Fin n) (y : Bool) :
    (∑ j, P i j * density p y j) = density (P.mulVec p) y i := by
  cases y
  · simp [density, mul_sub, sum_sub_distrib, hP i]
    rfl
  · rfl

/-- `lem:interpolate` Conditional pair probabilities are independent in either bit order. -/
theorem independentPairs (P : Mat K 3) (p : Vec K 3) (hP : unitRows P)
    (hi : LinearIndependent K (moments2 P p)) (rev : Bool) :
    LinearIndependent K (pairRows P p rev).row := by
  apply Fintype.linearIndependent_iff.mpr
  intro g h
  apply Fintype.linearIndependent_iff.mp hi g
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  have e2 := congrFun h 2
  have e3 := congrFun h 3
  funext u
  simp only [Matrix.row, Pi.smul_apply, pairRows, Finset.sum_apply, meanDensity P p hP] at e0 e1 e2 e3
  cases rev <;>
    simp [firstBit, lastBit, density, Fin.sum_univ_three] at e0 e1 e2 e3
  · fin_cases u <;> simp [moments2, Fin.sum_univ_three]
    · linear_combination e0 + e1 + e2 + e3
    · linear_combination e2 + e3
    · linear_combination e1 + e3
    · linear_combination e3
  · fin_cases u <;> simp [moments2, Fin.sum_univ_three]
    · linear_combination e0 + e1 + e2 + e3
    · linear_combination e1 + e3
    · linear_combination e2 + e3
    · linear_combination e3

end ThreeStateBlocks
