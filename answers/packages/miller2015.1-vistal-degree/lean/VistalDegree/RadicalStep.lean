import VistalDegree.Nonsquare
import VistalDegree.BaseChange
import VistalDegree.Primitive

/-! A concrete fresh-variable radical doubles the degree of a trace-zero primitive element. -/

noncomputable section
open Polynomial IntermediateField
open scoped RatFunc

namespace VistalDegree

attribute [local instance] Polynomial.algebra

def freshPolynomial {L : Type*} [Field L] (a : L) : (RatFunc L)[X] :=
  X ^ 2 - C (algebraMap L[X] (RatFunc L) (X ^ 2 + C (a ^ 2)))

lemma freshPolynomial_monic {L : Type*} [Field L] (a : L) :
    (freshPolynomial a).Monic := monic_X_pow_sub_C _ (by norm_num)

lemma freshPolynomial_natDegree {L : Type*} [Field L] (a : L) :
    (freshPolynomial a).natDegree = 2 := by
  unfold freshPolynomial
  exact natDegree_X_pow_sub_C _

lemma freshPolynomial_irreducible {L : Type*} [Field L] [CharZero L]
    {a : L} (ha : a ≠ 0) : Irreducible (freshPolynomial a) :=
  fresh_quadratic_irreducible ha

lemma fresh_root_sq {L : Type*} [Field L] (a : L) :
    (AdjoinRoot.root (freshPolynomial a)) ^ 2 =
      algebraMap (RatFunc L) (AdjoinRoot (freshPolynomial a))
        (algebraMap L[X] (RatFunc L) (X ^ 2 + C (a ^ 2))) := by
  let p := freshPolynomial a
  let α := AdjoinRoot.root p
  have h : aeval α p = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  change aeval α (X ^ 2 - C (algebraMap L[X] (RatFunc L) (X ^ 2 + C (a ^ 2)))) = 0 at h
  simpa only [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] using h

lemma fresh_root_finrank {L : Type*} [Field L] (a : L) :
    Module.finrank (RatFunc L) (AdjoinRoot (freshPolynomial a)) = 2 := by
  rw [PowerBasis.finrank (AdjoinRoot.powerBasis (freshPolynomial_monic a).ne_zero)]
  simp [AdjoinRoot.powerBasis_dim, freshPolynomial_natDegree]

lemma fresh_root_trace {L : Type*} [Field L] (a : L) :
    Algebra.trace (RatFunc L) (AdjoinRoot (freshPolynomial a))
      (AdjoinRoot.root (freshPolynomial a)) = 0 := by
  letI : Nontrivial (AdjoinRoot (freshPolynomial a)) :=
    AdjoinRoot.nontrivial _ (by
      rw [degree_eq_natDegree (freshPolynomial_monic a).ne_zero, freshPolynomial_natDegree]
      norm_num)
  let pb := AdjoinRoot.powerBasis (freshPolynomial_monic a).ne_zero
  have h := pb.trace_gen_eq_nextCoeff_minpoly
  rw [AdjoinRoot.minpoly_powerBasis_gen_of_monic (freshPolynomial_monic a)] at h
  have hnext : (freshPolynomial a).nextCoeff = 0 := by
    rw [nextCoeff_of_natDegree_pos (by rw [freshPolynomial_natDegree]; norm_num),
      freshPolynomial_natDegree]
    change (X ^ 2 - C (algebraMap L[X] (RatFunc L) (X ^ 2 + C (a ^ 2)))).coeff (2 - 1) = 0
    simp only [coeff_sub, coeff_X_pow, coeff_C]
    norm_num
  simpa only [pb, AdjoinRoot.powerBasis_gen, hnext, neg_zero] using h

/-- Membership in a generated field transports through a tower homomorphism. -/
lemma mapped_generator_mem {K L M : Type*} [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
    {β : L} (hgen : adjoin K {β} = ⊤) (F : IntermediateField K M)
    (hβ : algebraMap L M β ∈ F) (x : L) : algebraMap L M x ∈ F := by
  have hle : adjoin K {β} ≤ F.comap (Algebra.algHom K L M) :=
    adjoin_simple_le_iff.mpr hβ
  rw [hgen] at hle
  exact hle (show x ∈ (⊤ : IntermediateField K L) from trivial)

section Step

variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
    [Algebra K L] [FiniteDimensional K L] (β : L)
    [Fact (Irreducible (freshPolynomial (1 + β)))]

local notation "M" => RatFunc L
local notation "B" => RatFunc K
local notation "N" => AdjoinRoot (freshPolynomial (1 + β))
local notation "α" => AdjoinRoot.root (freshPolynomial (1 + β))
local notation "η" => algebraMap L M β

lemma radical_step_generator (hgen : adjoin K {β} = ⊤)
    (htrace : Algebra.trace K L β = 0) : adjoin B {α} = ⊤ := by
  letI := ratFunc_finite (K := K) (L := L)
  letI : FiniteDimensional M N := (freshPolynomial_monic (1 + β)).finite_adjoinRoot
  let A := adjoin B {α}
  have hα : α ∈ A := mem_adjoin_simple_self B α
  have hshift : algebraMap M N ((1 + η) ^ 2) ∈ A := by
    have hsq := fresh_root_sq (1 + β)
    have hX : algebraMap M N (RatFunc.X : M) =
        algebraMap B N (RatFunc.X : B) := by
      rw [IsScalarTower.algebraMap_apply B M N, ratFunc_map_X]
    have hc : algebraMap L[X] M (X ^ 2 + C ((1 + β) ^ 2)) =
        (RatFunc.X : M) ^ 2 + (1 + η) ^ 2 := by
      simp only [map_add, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
        ← RatFunc.algebraMap_eq_C, map_one]
    rw [hc, map_add, map_pow, hX] at hsq
    have heq : algebraMap M N ((1 + η) ^ 2) =
        α ^ 2 - (algebraMap B N (RatFunc.X : B)) ^ 2 := by
      linear_combination -hsq
    rw [heq]
    exact A.sub_mem (A.pow_mem hα 2) (A.pow_mem (A.algebraMap_mem _) 2)
  have hgenη := ratFunc_generator hgen
  have htraceη := ratFunc_trace_zero hgen htrace
  have hgenShift := adjoin_translate_sq_eq_top η htraceη hgenη
  have hcoeff : ∀ m : M, algebraMap M N m ∈ A :=
    mapped_generator_mem hgenShift A hshift
  have hpoly : ∀ p : M[X], aeval α p ∈ A := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simpa only [map_add] using A.add_mem hp hq
    | monomial n a =>
        rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_C, aeval_X]
        exact A.mul_mem (hcoeff a) (A.toSubalgebra.pow_mem hα n)
  apply top_unique
  intro x _
  induction x using AdjoinRoot.induction_on with
  | ih p => simpa only [AdjoinRoot.aeval_eq] using hpoly p

lemma radical_step_finrank : Module.finrank B N = 2 * Module.finrank K L := by
  letI := ratFunc_finite (K := K) (L := L)
  letI : FiniteDimensional M N := (freshPolynomial_monic (1 + β)).finite_adjoinRoot
  letI : Module.Free M N := Module.Free.of_divisionRing M N
  letI : Module.Free B M := Module.Free.of_divisionRing B M
  rw [← Module.finrank_mul_finrank B M N, RatFunc.finrank_ratFunc_ratFunc,
    fresh_root_finrank, mul_comm]

lemma radical_step_trace : Algebra.trace B N α = 0 := by
  letI := ratFunc_finite (K := K) (L := L)
  letI : FiniteDimensional M N := (freshPolynomial_monic (1 + β)).finite_adjoinRoot
  rw [← Algebra.trace_trace (S := M), fresh_root_trace, map_zero]

theorem radical_step_degree (hgen : adjoin K {β} = ⊤)
    (htrace : Algebra.trace K L β = 0) :
    (minpoly B α).natDegree = 2 * Module.finrank K L := by
  letI := ratFunc_finite (K := K) (L := L)
  letI : FiniteDimensional M N := (freshPolynomial_monic (1 + β)).finite_adjoinRoot
  letI : FiniteDimensional B N := FiniteDimensional.trans B M N
  rw [primitive_natDegree (radical_step_generator β hgen htrace), radical_step_finrank]

end Step
end VistalDegree
end
