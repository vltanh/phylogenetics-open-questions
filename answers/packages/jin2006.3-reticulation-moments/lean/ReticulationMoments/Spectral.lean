module

public import ReticulationMoments.Positive

set_option autoImplicit false

@[expose] public section

namespace ReticulationMoments.Proof

open MeasureTheory Finset

noncomputable section

variable {R I : Type} {X : I → Type}

open scoped RealInnerProductSpace

theorem spectral_rule {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {q : ℕ} (hq : Module.finrank ℝ E = q)
    (G B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (gs : ∀ x y, G x y = G y x) (bs : ∀ x y, B x y = B y x)
    (pd : ∀ x, x ≠ 0 → 0 < G x x)
    (bounds : ∀ x, 0 ≤ B x x ∧ B x x ≤ G x x) :
    ∃ (v : Fin q → E) (t : Fin q → Probability),
      (∀ i j, G (v i) (v j) = if i = j then 1 else 0) ∧
      (∀ i x, B (v i) x = (t i : ℝ) * G (v i) x) ∧
      (∀ x y, G x y = ∑ i, G x (v i) * G (v i) y) ∧
      (∀ x y, B x y = ∑ i, (t i : ℝ) * G x (v i) * G (v i) y) := by
  let c : InnerProductSpace.Core ℝ E := {
    inner := fun x y => G x y
    conj_inner_symm := by
      intro x y
      change (starRingEnd ℝ) (G y x) = G x y
      simpa using gs y x
    re_inner_nonneg := by
      intro x
      exact (bounds x).1.trans (bounds x).2
    add_left := by
      intro x y z
      change G (x+y) z = G x z + G y z
      rw [map_add,LinearMap.add_apply]
    smul_left := by
      intro x y r
      change G (r • x) y = (starRingEnd ℝ) r * G x y
      simp
    definite := fun x e => Classical.byContradiction fun ne => (pd x ne).ne' e }
  let _ : NormedAddCommGroup E := @InnerProductSpace.Core.toNormedAddCommGroup ℝ E _ _ _ c
  let _ : InnerProductSpace ℝ E := InnerProductSpace.ofCore c.toCore
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let T : E →ₗ[ℝ] E := {
    toFun := fun x => (InnerProductSpace.toDual ℝ E).symm (LinearMap.toContinuousLinearMap (B x))
    map_add' := by intro x y; simp only [map_add]
    map_smul' := by intro r x; simp }
  have repr (x y : E) : ⟪T x, y⟫ = B x y :=
    InnerProductSpace.toDual_symm_apply
  have hs : T.IsSymmetric := by
    intro x y
    rw [real_inner_comm (T y) x, repr, repr, bs]
  let b := hs.eigenvectorBasis hq
  let d := hs.eigenvalues hq
  have orth (i j : Fin q) : G (b i) (b j) = if i = j then 1 else 0 := b.inner_eq_ite i j
  have eq (i : Fin q) (x : E) : B (b i) x = d i * G (b i) x := by
    rw [← repr]
    have he : T (b i) = d i • b i := by
      simp [b,d]
    rw [he, real_inner_smul_left]
    rfl
  have range (i : Fin q) : d i ∈ Set.Icc (0:ℝ) 1 := by
    simpa only [eq, orth, ite_true, mul_one, Set.mem_Icc] using bounds (b i)
  refine ⟨b, fun i => ⟨d i,range i⟩, orth, eq, fun x y => (b.sum_inner_mul_inner x y).symm, ?_⟩
  intro x y
  rw [← repr, ← b.sum_inner_mul_inner]
  apply sum_congr rfl
  intro i _
  rw [repr,bs,eq,gs]
  rfl

end

end ReticulationMoments.Proof
