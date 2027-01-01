module

public import CasterGTR.Separation
public import CasterGTR.Repeated
import Caster.Foundations.SiteLawAux
import Mathlib.Analysis.Matrix.Normed

/-! # From an arbitrary pattern contrast to its spectral coefficients -/

@[expose] public noncomputable section

open Finset Phylogenetics Caster
open scoped Classical Matrix.Norms.Operator

namespace CasterGTR

variable {α ι : Type*} [Fintype α] [Fintype ι]

abbrev Pattern (α : Type*) := Leaves → α

/-- Coordinates of a function on four states in the tensor product basis. -/
def coefficients (f : Module.Basis ι ℝ (α → ℝ)) (W : Pattern α → ℝ) (m : Modes ι) :=
  ∑ y : Pattern α, W y * ∏ i, f.repr (fun a => if y i = a then 1 else 0) (m i)

/-- Tensor products span the full pattern space, including scores without
any symmetry under permuting taxa. Paper `lem:tensor`. -/
theorem expand (f : Module.Basis ι ℝ (α → ℝ)) (W : Pattern α → ℝ) (z : Pattern α) :
    W z = ∑ m : Modes ι, coefficients f W m * ∏ i, f (m i) (z i) := by
  unfold coefficients
  simp only [sum_mul, mul_assoc, ← prod_mul_distrib]
  rw [sum_comm]
  have entry (i : Leaves) (y : Pattern α) :
      ∑ j, f.repr (fun a => if y i = a then 1 else 0) j * f j (z i) =
        if y i = z i then 1 else 0 := by
    have e := congrFun (f.sum_repr (fun a => if y i = a then 1 else 0)) (z i)
    rw [Finset.sum_apply] at e
    exact e
  have hv (y : Pattern α) : ∏ i, (if y i = z i then (1 : ℝ) else 0) =
      if y = z then 1 else 0 := by
    by_cases h : y = z
    · simp [h]
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
      rw [ite_eq_right h]
      exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  have hprod (y : Pattern α) := Fintype.prod_sum (κ := fun _ : Leaves => ι)
    (fun i j => f.repr (fun a => if y i = a then 1 else 0) j * f j (z i))
  simp_rw [← mul_sum, ← hprod, entry, hv]
  simp

variable [DecidableEq α]

/-- Order the states according to the internal edge, with leaf zero first. -/
def inOrder (W : Pattern α → ℝ) (q : Fin 3) (a b c d : α) : ℝ :=
  W (![![a,b,c,d], ![a,d,b,c], ![a,c,d,b]] q)

/-- Expected value of the contrast under the quartet site law. -/
def patternMean (π : α → ℝ) (Q : Matrix α α ℝ) (W : Pattern α → ℝ) : Contrast :=
  fun q s x => cons_quartetMean (quartetPatternProb π Q) (s 0) (s (mate 0 q))
    (s (mate 0 (q+1))) (s (mate 0 (q+2))) x (inOrder W q)
omit [Fintype α] [Fintype ι] [DecidableEq α] in
private theorem reorder (f : ι → α → ℝ) (m : Modes ι) (q : Fin 3) (a b c d : α) :
    inOrder (fun z => ∏ i, f (m i) (z i)) q a b c d =
      f (m 0) a * f (m (mate 0 q)) b * f (m (mate 0 (q+1))) c * f (m (mate 0 (q+2))) d := by
  fin_cases q <;> simp [inOrder, mate, Fin.prod_univ_four, Fin.reduceFinMk, Fin.reduceAdd] <;> ring

theorem mean_sum {J : Type*} [Fintype J] (π : α → ℝ) (Q : Matrix α α ℝ)
    (W : J → Pattern α → ℝ) (c : J → ℝ) (q : Fin 3) (s : Leaves → ℝ) (x : ℝ) :
    patternMean π Q (fun z => ∑ j, c j * W j z) q s x =
      ∑ j, c j * patternMean π Q (W j) q s x := by
  unfold patternMean cons_quartetMean inOrder
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  exact sum_congr rfl fun j _ => by ring

/-- Endpoint distribution on a stationary internal edge. -/
def joint (π : α → ℝ) (Q : Matrix α α ℝ) (x : ℝ) (u v : α) : ℝ :=
  π u * transition Q x u v

omit [Fintype ι] in
/-- A tensor of leaf eigenfunctions factors through the internal edge. Paper `lem:tensor`. -/
theorem tensor_mean {f : ι → α → ℝ} {Q : Matrix α α ℝ} {rate : ι → ℝ}
    (hf : ∀ i, Repeated.Mode Q (rate i) (f i)) (π : α → ℝ)
    (m : Modes ι) (q : Fin 3) (s : Leaves → ℝ) (x : ℝ) :
    patternMean π Q (fun z => ∏ i, f (m i) (z i)) q s x =
      internal (joint π Q) f m x q * pendant rate m s := by
  unfold patternMean
  rw [show inOrder (fun z => ∏ i, f (m i) (z i)) q = _ from
    funext fun a => funext fun b => funext fun c => funext fun d => reorder f m q a b c d]
  rw [Repeated.productMean π (hf _) (hf _) (hf _) (hf _)]
  have eh : -(rate (m 0) * s 0 + rate (m (mate 0 q)) * s (mate 0 q) +
      rate (m (mate 0 (q+1))) * s (mate 0 (q+1)) +
      rate (m (mate 0 (q+2))) * s (mate 0 (q+2))) =
      ∑ i, -(rate (m i) * s i) := by
    fin_cases q <;> simp [mate, Fin.sum_univ_four, Fin.reduceFinMk, Fin.reduceAdd] <;> ring
  rw [eh]
  unfold internal joint pendant
  ring

theorem spectral_expansion {f : Module.Basis ι ℝ (α → ℝ)}
    {Q : Matrix α α ℝ} {rate : ι → ℝ} (hf : ∀ i, Repeated.Mode Q (rate i) (f i))
    (π : α → ℝ) (W : Pattern α → ℝ) :
    patternMean π Q W = treeMean rate (joint π Q) f (coefficients f W) := by
  funext q s x
  have e : W = fun z => ∑ m, coefficients f W m * ∏ i, f (m i) (z i) :=
    funext (expand f W)
  conv_lhs => rw [e, mean_sum π Q (fun m z => ∏ i, f (m i) (z i)) (coefficients f W)]
  refine sum_congr rfl fun m _ => ?_
  rw [tensor_mean hf, mul_assoc]

end CasterGTR
