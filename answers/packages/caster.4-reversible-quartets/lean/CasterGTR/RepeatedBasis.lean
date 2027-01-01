module

public import CasterGTR.Repeated
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.FinCases

/-! # Diagonalization by detailed balance -/

@[expose] public noncomputable section

open Finset Phylogenetics CasterGTR.Repeated

namespace CasterGTR

variable {α : Type*} [Fintype α] [DecidableEq α] {Q : Matrix α α ℝ} {π : α → ℝ}

/-- Detailed balance makes the generator symmetric after weighting
coordinates by the square roots of the equilibrium frequencies. Paper `lem:tensor`. -/
theorem eigenbasis (hπ : ∀ i, 0 < π i) (hr : IsReversible π Q) :
    ∃ (b : Module.Basis α ℝ (α → ℝ)) (rate : α → ℝ), ∀ i, Mode Q (rate i) (b i) := by
  let d := fun i => Real.sqrt (π i)
  have hd : ∀ i, d i ≠ 0 := fun i => (Real.sqrt_pos.2 (hπ i)).ne'
  have hd₂ : ∀ i, d i ^ 2 = π i := fun i => Real.sq_sqrt (hπ i).le
  let A : Matrix α α ℝ := Matrix.of fun i j => d i * Q i j / d j
  have hA : A.IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    simp only [star_trivial, A, Matrix.of_apply]
    rw [div_eq_div_iff (hd i) (hd j)]
    calc
      _ = d j ^ 2 * Q j i := by ring
      _ = d i ^ 2 * Q i j := by rw [hd₂, hd₂, hr]
      _ = _ := by ring
  let scale : (α → ℝ) ≃ₗ[ℝ] (α → ℝ) :=
    { toFun := fun v i => v i / d i
      invFun := fun v i => v i * d i
      map_add' := fun v w => by ext i; simp [add_div]
      map_smul' := fun a v => by ext i; simp [mul_div_assoc]
      left_inv := fun v => by ext i; exact div_mul_cancel₀ (v i) (hd i)
      right_inv := fun v => by ext i; exact mul_div_cancel_right₀ (v i) (hd i) }
  let T := (WithLp.linearEquiv 2 ℝ (α → ℝ)).trans scale
  refine ⟨hA.eigenvectorBasis.toBasis.map T, fun k => -hA.eigenvalues k, ?_⟩
  intro k i
  rw [Module.Basis.map_apply, OrthonormalBasis.coe_toBasis, neg_neg]
  let v := (hA.eigenvectorBasis k).ofLp
  have hk : ∑ j, A i j * v j = hA.eigenvalues k * v i := congrFun (hA.mulVec_eigenvectorBasis k) i
  change ∑ j, Q i j * (v j / d j) = hA.eigenvalues k * (v i / d i)
  rw [← mul_div_assoc, ← hk, Finset.sum_div]
  refine sum_congr rfl fun j _ => ?_
  simp only [A, Matrix.of_apply]
  field_simp [hd i, hd j]

omit [DecidableEq α] in
/-- Failure of simplicity supplies a pair of independent modes. -/
theorem repeated_of_collision {ι : Type*} {rate : ι → ℝ}
    {b : Module.Basis ι ℝ (α → ℝ)} (hm : ∀ i, Mode Q (rate i) (b i))
    (hc : ¬ Function.Injective rate) :
    ∃ (r : ℝ) (f g : α → ℝ), Mode Q r f ∧ Mode Q r g ∧ LinearIndependent ℝ ![f, g] := by
  unfold Function.Injective at hc
  push Not at hc
  obtain ⟨i, j, h, hij⟩ := hc
  have hs : Function.Injective ![i,j] := by
    intro u v
    fin_cases u <;> fin_cases v <;> simp [hij, hij.symm]
  refine ⟨rate i, b i, b j, hm i, by rw [h]; exact hm j, ?_⟩
  have heq : ![b i,b j] = ⇑b ∘ ![i,j] := by funext u; fin_cases u <;> rfl
  rw [heq]
  exact b.linearIndependent.comp _ hs

omit [DecidableEq α] in
private theorem coord_zero {ι : Type*} {rate : ι → ℝ}
    {b : Module.Basis ι ℝ (α → ℝ)} (hm : ∀ i, Mode Q (rate i) (b i))
    {r : ℝ} {f : α → ℝ} (hf : Mode Q r f) {i : ι} (hi : rate i ≠ r) :
    b.repr f i = 0 := by
  classical
  have hc : (b.coord i).comp Q.mulVecLin = (-rate i) • b.coord i := by
    apply b.ext
    intro j
    have hQ : Q.mulVecLin (b j) = (-rate j) • b j := funext (hm j)
    rw [LinearMap.comp_apply, hQ, map_smul, LinearMap.smul_apply,
      Module.Basis.coord_apply, Module.Basis.repr_self_apply]
    split <;> simp_all
  have hf' : Q.mulVecLin f = (-r) • f := funext hf
  have e := DFunLike.congr_fun hc f
  rw [LinearMap.comp_apply, hf', map_smul, LinearMap.smul_apply,
    Module.Basis.coord_apply, smul_eq_mul, smul_eq_mul] at e
  exact (mul_eq_zero.mp (show (rate i - r) * (b.repr f) i = 0 by linarith)).resolve_left
    (sub_ne_zero.mpr hi)

omit [DecidableEq α] in
/-- A repeated eigenvalue can be recognized in any eigenbasis. -/
theorem repeated_iff_collision {ι : Type*} {rate : ι → ℝ}
    {b : Module.Basis ι ℝ (α → ℝ)} (hm : ∀ i, Mode Q (rate i) (b i)) :
    (∃ (r : ℝ) (f g : α → ℝ), Mode Q r f ∧ Mode Q r g ∧ LinearIndependent ℝ ![f, g]) ↔
      ¬ Function.Injective rate := by
  refine ⟨?_, repeated_of_collision hm⟩
  rintro ⟨r, f, g, hf, hg, hind⟩ hinj
  obtain ⟨hgn, hfg⟩ := linearIndependent_fin2.mp hind
  change g ≠ 0 at hgn
  obtain ⟨i, hi⟩ : ∃ i, b.repr g i ≠ 0 := by
    by_contra! h
    exact hgn (b.ext_elem fun j => by simp [h])
  have hri : rate i = r := by_contra fun h => hi (coord_zero hm hg h)
  apply hfg (b.repr f i / b.repr g i)
  change (b.repr f i / b.repr g i) • g = f
  apply b.ext_elem
  intro j
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
  by_cases h : rate j = r
  · rw [hinj (h.trans hri.symm), div_mul_cancel₀ _ hi]
  · rw [coord_zero hm hf h, coord_zero hm hg h, mul_zero]

end CasterGTR
