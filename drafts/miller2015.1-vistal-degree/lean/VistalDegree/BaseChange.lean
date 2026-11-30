import Mathlib

/-! Purely transcendental base change for the concrete radical tower. -/

noncomputable section
open Polynomial IntermediateField
open scoped RatFunc

namespace VistalDegree

attribute [local instance] Polynomial.algebra

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

lemma ratFunc_map_X :
    algebraMap (RatFunc K) (RatFunc L) (RatFunc.X : RatFunc K) =
      (RatFunc.X : RatFunc L) := by
  change algebraMap (RatFunc K) (RatFunc L)
      (algebraMap K[X] (RatFunc K) X) = algebraMap L[X] (RatFunc L) X
  rw [← IsScalarTower.algebraMap_apply K[X] (RatFunc K) (RatFunc L)]
  rw [IsScalarTower.algebraMap_apply K[X] L[X] (RatFunc L)]
  change algebraMap L[X] (RatFunc L) (Polynomial.map (algebraMap K L) X) =
    algebraMap L[X] (RatFunc L) X
  rw [Polynomial.map_X]

/-- Adjoining a fresh variable preserves a concrete primitive generator. -/
theorem ratFunc_generator {β : L} (hgen : adjoin K {β} = ⊤) :
    adjoin (RatFunc K) {algebraMap L (RatFunc L) β} = ⊤ := by
  let M := adjoin (RatFunc K) {algebraMap L (RatFunc L) β}
  have hconst : ∀ x : L, algebraMap L (RatFunc L) x ∈ M := by
    intro x
    have hx : x ∈ adjoin K {β} := by rw [hgen]; trivial
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
        obtain rfl : x = β := Set.mem_singleton_iff.mp hx
        exact subset_adjoin (RatFunc K) _ (by simp)
    | algebraMap x =>
        rw [← IsScalarTower.algebraMap_apply K L (RatFunc L),
          IsScalarTower.algebraMap_apply K (RatFunc K) (RatFunc L)]
        exact M.algebraMap_mem _
    | add x y hx hy ihx ihy =>
        simpa only [map_add] using M.add_mem ihx ihy
    | inv x hx ihx =>
        simpa only [map_inv₀] using M.inv_mem ihx
    | mul x y hx hy ihx ihy =>
        simpa only [map_mul] using M.mul_mem ihx ihy
  have hX : (RatFunc.X : RatFunc L) ∈ M := by
    rw [← ratFunc_map_X (K := K) (L := L)]
    exact M.algebraMap_mem _
  have hpoly : ∀ p : L[X], algebraMap L[X] (RatFunc L) p ∈ M := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simpa only [map_add] using M.add_mem hp hq
    | monomial n a =>
        rw [RatFunc.algebraMap_monomial]
        exact M.mul_mem (hconst a) (M.pow_mem hX n)
  apply top_unique
  intro f _
  induction f using RatFunc.induction_on with
  | f p q hq => exact M.div_mem (hpoly p) (hpoly q)

lemma primitive_natDegree [FiniteDimensional K L] {β : L}
    (hgen : adjoin K {β} = ⊤) :
    (minpoly K β).natDegree = Module.finrank K L := by
  let pb := PowerBasis.ofAdjoinSimpleEqTop (IsIntegral.of_finite K β) hgen
  have h := pb.finrank
  simpa only [pb, PowerBasis.ofAdjoinSimpleEqTop_dim] using h.symm

lemma ratFunc_finite [FiniteDimensional K L] :
    FiniteDimensional (RatFunc K) (RatFunc L) :=
  FiniteDimensional.of_finrank_pos (by
    rw [RatFunc.finrank_ratFunc_ratFunc K L]
    exact Module.finrank_pos)

/-- The actual minimal polynomial, not only its degree, survives fresh-variable extension. -/
theorem ratFunc_minpoly [FiniteDimensional K L] {β : L}
    (hgen : adjoin K {β} = ⊤) :
    minpoly (RatFunc K) (algebraMap L (RatFunc L) β) =
      (minpoly K β).map (algebraMap K (RatFunc K)) := by
  letI := ratFunc_finite (K := K) (L := L)
  have hgen' := ratFunc_generator hgen
  symm
  apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le
  · exact minpoly.monic (IsIntegral.of_finite _ _)
  · exact (minpoly.monic (IsIntegral.of_finite K β)).map _
  · exact minpoly.dvd_map_of_isScalarTower' K (RatFunc K) (RatFunc L) β
  · rw [Polynomial.natDegree_map,
      primitive_natDegree hgen', RatFunc.finrank_ratFunc_ratFunc K L,
      primitive_natDegree hgen]

/-- Trace zero is retained by the same concrete base change. -/
theorem ratFunc_trace_zero [FiniteDimensional K L] {β : L}
    (hgen : adjoin K {β} = ⊤) (htrace : Algebra.trace K L β = 0) :
    Algebra.trace (RatFunc K) (RatFunc L) (algebraMap L (RatFunc L) β) = 0 := by
  letI := ratFunc_finite (K := K) (L := L)
  let pb := PowerBasis.ofAdjoinSimpleEqTop (IsIntegral.of_finite K β) hgen
  let pb' := PowerBasis.ofAdjoinSimpleEqTop
    (IsIntegral.of_finite (RatFunc K) (algebraMap L (RatFunc L) β))
    (ratFunc_generator hgen)
  have hold : (minpoly K β).nextCoeff = 0 := by
    have h := pb.trace_gen_eq_nextCoeff_minpoly
    simp only [pb, PowerBasis.ofAdjoinSimpleEqTop_gen] at h
    rw [htrace] at h
    exact neg_eq_zero.mp h.symm
  have hnew := pb'.trace_gen_eq_nextCoeff_minpoly
  simp only [pb', PowerBasis.ofAdjoinSimpleEqTop_gen] at hnew
  rw [hnew, ratFunc_minpoly hgen, Polynomial.nextCoeff_map_eq, hold, map_zero, neg_zero]

end VistalDegree
end
