module

public import CycleSpectral.Rows

@[expose] public noncomputable section

namespace CycleSpectral

open Finset

private lemma four_parent (p : Parameters 4) (j : ℕ) (r s : Fin 4) :
    parentMatrix p j r s = parentTerm p j r s 0 1 2 3 := by
  let f := fun z : Fin 4 × Fin 4 × Fin 4 × Fin 4 =>
    parentTerm p j r s z.1 z.2.1 z.2.2.1 z.2.2.2
  have he : ∑ z, f z = parentMatrix p j r s := by
    simp only [Fintype.sum_prod_type]
    rfl
  rw [← he]
  apply sum_eq_single_of_mem (0,1,2,3) (mem_univ _)
  rintro ⟨a,b,c,e⟩ _ hn
  have h : ¬(a < b ∧ b < c ∧ c < e) := by
    simp only [ne_eq,Prod.mk.injEq] at hn
    omega
  simp [f,parentTerm,h]

private def square (a b c : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0,a,b,c; a,0,c,b; b,c,0,a; c,b,a,0]

private def vecU : Fin 4 → ℝ := ![1/2,1/2,-1/2,-1/2]
private def vecV : Fin 4 → ℝ := ![1/2,-1/2,-1/2,1/2]

set_option maxHeartbeats 1800000 in
private lemma square_model (p : Parameters 4) (hp : Positive p) :
    ∃ a b c, b < a ∧ b < c ∧ populationF p = square a b c := by
  let g := p.inheritance
  let x := p.survival 0
  let y := p.survival 1
  let b := (g*x + (1-g)*y) / 3
  have h₁ : 0 < g * (1-x) := mul_pos hp.1 (sub_pos.mpr (hp.2.2 0).2)
  have h₂ : 0 < (1-g) * (1-y) := mul_pos (sub_pos.mpr hp.2.1) (sub_pos.mpr (hp.2.2 1).2)
  refine ⟨b+g*(1-x),b,b+(1-g)*(1-y),by linarith,by linarith,?_⟩
  ext i j
  simp only [populationF,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,four_parent]
  fin_cases i <;> fin_cases j <;>
    simp +decide [parentTerm,samePair,Fin.prod_univ_succ,square,g,b,x,y] <;> ring

private lemma square_eigen (a b c : ℝ) :
    applyMatrix (square a b c) vecU = (fun i => (a-b-c)*vecU i) ∧
    applyMatrix (square a b c) vecV = (fun i => (c-b-a)*vecV i) := by
  constructor <;> ext i <;> fin_cases i <;>
    simp [square,vecU,vecV,applyMatrix,Fin.sum_univ_succ] <;> ring

private lemma square_complement (a b c : ℝ) (w : Fin 4 → ℝ)
    (hw : Centered w) (hu : dot w vecU = 0) (hv : dot w vecV = 0) :
    dot w (applyMatrix (square a b c) w) = (b-a-c) * dot w w := by
  simp [Centered,dot,vecU,vecV,Fin.sum_univ_succ] at hw hu hv
  have h₁ : w 1 = -w 0 := by linarith
  have h₂ : w 2 = w 0 := by linarith
  have h₃ : w 3 = -w 0 := by linarith
  simp [dot,applyMatrix,square,Fin.sum_univ_succ,h₁,h₂,h₃]
  ring

private lemma square_angles :
    AngularOrder (fun i => (vecU i,vecV i)) (Equiv.refl _) ∧
    AngularOrder (fun i => (vecV i,vecU i)) (Equiv.refl _) := by
  constructor
  · refine ⟨fun i => ?_,2,true,?_⟩
    · fin_cases i <;> norm_num [vecU,vecV]
    intro i j h
    fin_cases i <;> fin_cases j <;> norm_num at h
    all_goals norm_num [cycleIndex,vecU,vecV,polar,Real.arctan_neg,Real.arctan_one]
    all_goals linarith [Real.pi_pos]
  refine ⟨fun i => ?_,2,false,?_⟩
  · fin_cases i <;> norm_num [vecU,vecV]
  intro i j h
  fin_cases i <;> fin_cases j <;> norm_num at h
  all_goals norm_num [cycleIndex,rotateIndex,vecU,vecV,polar,Real.arctan_neg,Real.arctan_one]
  all_goals linarith [Real.pi_pos]

/-- The square embedding has consecutive wedge magnitude one half. -/
theorem four_margin (p : Parameters 4) (hp : Positive p) :
    ∃ (plane : TwoPlane (populationF p)) (δ : ℝ),
      0 < δ ∧ Separated plane δ ∧ HasMargin (points plane) (Equiv.refl _) (1/2) ∧
      ∀ i, plane.u i ^ 2 + plane.v i ^ 2 = 1/2 ∧
        plane.u i * plane.u (rotateIndex i 1) + plane.v i * plane.v (rotateIndex i 1) = 0 := by
  obtain ⟨a,b,c,h₁,h₂,he⟩ := square_model p hp
  rw [he]
  obtain ⟨hu,hv⟩ := square_eigen a b c
  have hU : dot vecU vecU = 1 := by norm_num [dot,vecU,Fin.sum_univ_succ]
  have hV : dot vecV vecV = 1 := by norm_num [dot,vecV,Fin.sum_univ_succ]
  have hcU : Centered vecU := by norm_num [Centered,vecU,Fin.sum_univ_succ]
  have hcV : Centered vecV := by norm_num [Centered,vecV,Fin.sum_univ_succ]
  rcases le_total c a with h|h
  · let pl : TwoPlane (square a b c) := ⟨vecU,vecV,a-b-c,c-b-a,hu,hv,hU,hV,
      by norm_num [dot,vecU,vecV,Fin.sum_univ_succ],hcU,hcV,by linarith⟩
    refine ⟨pl,2*(c-b),by linarith,?_,⟨square_angles.1,?_⟩,?_⟩
    · intro w hw hwu hwv
      rw [square_complement a b c w hw hwu hwv]
      exact le_of_eq (by dsimp [pl]; ring)
    · intro i
      fin_cases i <;> norm_num [points,pl,vecU,vecV,wedge,rotateIndex]
    intro i
    fin_cases i <;> norm_num [pl,vecU,vecV,rotateIndex]
  let pl : TwoPlane (square a b c) := ⟨vecV,vecU,c-b-a,a-b-c,hv,hu,hV,hU,
    by norm_num [dot,vecU,vecV,Fin.sum_univ_succ],hcV,hcU,by linarith⟩
  refine ⟨pl,2*(a-b),by linarith,?_,⟨square_angles.2,?_⟩,?_⟩
  · intro w hw hwu hwv
    rw [square_complement a b c w hw hwv hwu]
    exact le_of_eq (by dsimp [pl]; ring)
  · intro i
    fin_cases i <;> norm_num [points,pl,vecU,vecV,wedge,rotateIndex]
  intro i
  fin_cases i <;> norm_num [pl,vecU,vecV,rotateIndex]

/-- A positive four-component cycle gives perpendicular consecutive rays. -/
theorem four_recovery (p : Parameters 4) (hp : Positive p) :
    ∃ (plane : TwoPlane (populationF p)) (δ : ℝ),
      0 < δ ∧ Separated plane δ ∧ AngularOrder (points plane) (Equiv.refl _) ∧
      ∀ i, plane.u i ^ 2 + plane.v i ^ 2 = 1/2 ∧
        plane.u i * plane.u (rotateIndex i 1) + plane.v i * plane.v (rotateIndex i 1) = 0 := by
  obtain ⟨pl,δ,hd,hsep,hm,h⟩ := four_margin p hp
  exact ⟨pl,δ,hd,hsep,hm.1,h⟩

end CycleSpectral
