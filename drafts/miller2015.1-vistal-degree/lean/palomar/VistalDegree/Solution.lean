import Mathlib

/-! Independent replay of the canonical proof modules. -/

/- SOURCE MODULE: Nonsquare -/
/-!
The fresh-variable quadratic step used in the degree induction.
-/

noncomputable section
open Polynomial

namespace VistalDegreeChallenge

variable {K : Type*} [Field K] [CharZero K]

/-- A polynomial square cannot equal `X²+a²` when `a` is nonzero. -/
theorem polynomial_sq_ne_X_sq_add {a : K} (ha : a ≠ 0) (p : K[X]) :
    p ^ 2 ≠ X ^ 2 + C (a ^ 2) := by
  intro h
  have hdeg : 2 * p.natDegree = 2 := by
    have hd := congrArg Polynomial.natDegree h
    simpa only [natDegree_pow, natDegree_X_pow_add_C] using hd
  have hpdeg : p.natDegree ≤ 1 := by omega
  obtain ⟨u, v, hp⟩ := exists_eq_X_add_C_of_natDegree_le_one hpdeg
  rw [hp] at h
  have hexpand : (C u * X + C v : K[X]) ^ 2 =
      C (u ^ 2) * X ^ 2 + C (2 * u * v) * X + C (v ^ 2) := by
    simp only [map_pow, map_mul, map_ofNat]
    ring
  rw [hexpand] at h
  have h2 : u ^ 2 = 1 := by
    have hc := congrArg (fun q : K[X] => q.coeff 2) h
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hc
    simpa using hc
  have h1 : 2 * u * v = 0 := by
    have hc := congrArg (fun q : K[X] => q.coeff 1) h
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hc
    simpa using hc
  have h0 : v ^ 2 = a ^ 2 := by
    have hc := congrArg (fun q : K[X] => q.coeff 0) h
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hc
    simpa using hc
  have hu : u ≠ 0 := by
    intro hu0
    simp [hu0] at h2
  have hv : v = 0 :=
    (mul_eq_zero.mp h1).resolve_left (mul_ne_zero (by norm_num) hu)
  have ha2 : a ^ 2 = 0 := by simpa [hv] using h0.symm
  exact ha (sq_eq_zero_iff.mp ha2)

/-- The same nonsquare statement in the actual rational-function field. -/
theorem ratFunc_sq_ne_X_sq_add {a : K} (ha : a ≠ 0) (r : RatFunc K) :
    r ^ 2 ≠ algebraMap K[X] (RatFunc K) (X ^ 2 + C (a ^ 2)) := by
  intro hr
  have hint : IsIntegral K[X] (r ^ 2) := by
    rw [hr]
    exact isIntegral_algebraMap
  obtain ⟨p, hp⟩ :=
    IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
      (R := K[X]) (K := RatFunc K) (n := 2) (by norm_num) hint
  have hpoly : p ^ 2 = X ^ 2 + C (a ^ 2) := by
    apply IsFractionRing.injective K[X] (RatFunc K)
    simpa only [map_pow, hp] using hr
  exact polynomial_sq_ne_X_sq_add ha p hpoly

/-- The quadratic whose root performs one fresh radial fold is irreducible. -/
theorem fresh_quadratic_irreducible {a : K} (ha : a ≠ 0) :
    Irreducible (X ^ 2 - C
      (algebraMap K[X] (RatFunc K) (X ^ 2 + C (a ^ 2))) : (RatFunc K)[X]) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · simp only [natDegree_X_pow_sub_C, Finset.mem_Icc]
    omega
  · intro r hr
    have heq : r ^ 2 =
        algebraMap K[X] (RatFunc K) (X ^ 2 + C (a ^ 2)) := by
      simpa only [IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] using hr
    exact ratFunc_sq_ne_X_sq_add ha r heq

end VistalDegreeChallenge
end

/- SOURCE MODULE: BaseChange -/
/-! Purely transcendental base change for the concrete radical tower. -/

noncomputable section
open Polynomial IntermediateField
open scoped RatFunc

namespace VistalDegreeChallenge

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

end VistalDegreeChallenge
end

/- SOURCE MODULE: Primitive -/
/-!
A trace-zero element is recovered from the square of its translate by one.
This is the primitive-element step in the radial-fold degree induction.
-/

noncomputable section

open Polynomial IntermediateField Module

namespace VistalDegreeChallenge

variable {K L : Type*} [Field K] [CharZero K] [Field L]
  [Algebra K L] [FiniteDimensional K L]

/-- In characteristic zero, a trace-zero element belongs to every intermediate
field containing `(1 + b)^2`.  The proof computes the relative quadratic trace
if `b` were outside that field, and then uses transitivity of trace. -/
theorem mem_of_trace_zero_of_translate_sq_mem (b : L)
    (hb : Algebra.trace K L b = 0) (F : IntermediateField K L)
    (hsq : (1 + b) ^ 2 ∈ F) : b ∈ F := by
  classical
  by_contra hnot
  let c : F := ⟨(1 + b) ^ 2, hsq⟩
  let p : F[X] := (X + C 1) ^ 2 - C c
  have hpdeg : p.natDegree = 2 := by
    simp [p, natDegree_pow]
  have hpexpand : p = X ^ 2 + C (2 : F) * X + C (1 - c) := by
    dsimp [p]
    simp only [map_sub, map_one, map_ofNat]
    ring
  have hpmonic : p.Monic := by
    change p.coeff p.natDegree = 1
    rw [hpdeg, hpexpand]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  have hroot : aeval b p = 0 := by
    dsimp [p]
    simp only [map_sub, map_pow, map_add, aeval_X, aeval_C, map_one]
    change (b + 1) ^ 2 - (1 + b) ^ 2 = 0
    ring
  have hint : IsIntegral F b := IsIntegral.of_finite F b
  have hmin2 : 2 ≤ (minpoly F b).natDegree := by
    apply (minpoly.two_le_natDegree_iff hint).2
    rintro ⟨r, hr⟩
    apply hnot
    exact hr ▸ r.property
  have hpmin : p = minpoly F b :=
    eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hpmonic
      (minpoly.dvd F b hroot) (by simpa only [hpdeg] using hmin2)
  have hpnext : p.nextCoeff = (2 : F) := by
    rw [nextCoeff_of_natDegree_pos (by omega), hpdeg, hpexpand]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  have hrel : Algebra.trace F L b =
      (finrank F⟮b⟯ L : F) * (-2) := by
    rw [trace_eq_finrank_mul_minpoly_nextCoeff, ← hpmin, hpnext]
  have hrelmap : Algebra.trace F L b =
      algebraMap K F ((finrank F⟮b⟯ L : K) * (-2)) := by
    rw [hrel, map_mul, map_natCast, map_neg, map_ofNat]
  have ht : Algebra.trace K L b =
      (finrank K F : K) * ((finrank F⟮b⟯ L : K) * (-2)) := by
    rw [← Algebra.trace_trace (S := F), hrelmap, Algebra.trace_algebraMap]
    simp only [nsmul_eq_mul]
  have hleft : (finrank K F : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (finrank_pos : 0 < finrank K F))
  have hright : (finrank F⟮b⟯ L : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (finrank_pos : 0 < finrank F⟮b⟯ L))
  have hnonzero : (finrank K F : K) * ((finrank F⟮b⟯ L : K) * (-2)) ≠ 0 :=
    mul_ne_zero hleft (mul_ne_zero hright (by norm_num))
  exact hnonzero (ht.symm.trans hb)

/-- Translating a trace-zero element by one and squaring preserves its simple
field extension.  In particular, the translate-square remains primitive. -/
theorem adjoin_translate_sq_eq (b : L) (hb : Algebra.trace K L b = 0) :
    K⟮(1 + b) ^ 2⟯ = K⟮b⟯ := by
  apply le_antisymm
  · apply adjoin_simple_le_iff.mpr
    exact pow_mem (add_mem (one_mem _) (mem_adjoin_simple_self K b)) 2
  · apply adjoin_simple_le_iff.mpr
    exact mem_of_trace_zero_of_translate_sq_mem b hb _
      (mem_adjoin_simple_self K ((1 + b) ^ 2))

/-- The form used at each step of the concrete radical tower. -/
theorem adjoin_translate_sq_eq_top (b : L) (hb : Algebra.trace K L b = 0)
    (hgen : K⟮b⟯ = ⊤) : K⟮(1 + b) ^ 2⟯ = ⊤ := by
  rw [adjoin_translate_sq_eq b hb, hgen]

end VistalDegreeChallenge

end

/- SOURCE MODULE: RadicalStep -/
/-! A concrete fresh-variable radical doubles the degree of a trace-zero primitive element. -/

noncomputable section
open Polynomial IntermediateField
open scoped RatFunc

namespace VistalDegreeChallenge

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
end VistalDegreeChallenge
end

/- SOURCE MODULE: Tower -/
/-! The explicit nested-radical tower, with no degree-growth hypotheses. -/

noncomputable section
open Polynomial IntermediateField
open scoped RatFunc

namespace VistalDegreeChallenge

attribute [local instance] Polynomial.algebra

structure RadicalStage where
  K : Type
  L : Type
  [fieldK : Field K]
  [fieldL : Field L]
  [charK : CharZero K]
  [charL : CharZero L]
  [algebra : Algebra K L]
  [finite : FiniteDimensional K L]
  generator : L
  generates : adjoin K {generator} = ⊤
  trace_zero : Algebra.trace K L generator = 0

namespace RadicalStage

attribute [instance] fieldK fieldL charK charL algebra finite

lemma shift_ne_zero (S : RadicalStage) : 1 + S.generator ≠ 0 := by
  intro h
  have hg : S.generator = algebraMap S.K S.L (-1) := by
    simp only [map_neg, map_one]
    linear_combination h
  have ht := S.trace_zero
  rw [hg, Algebra.trace_algebraMap] at ht
  have hn : (Module.finrank S.K S.L : S.K) = 0 := by
    simpa only [nsmul_eq_mul, mul_neg, mul_one, neg_eq_zero] using ht
  exact (Nat.cast_ne_zero.mpr
    (Nat.ne_of_gt (Module.finrank_pos : 0 < Module.finrank S.K S.L))) hn

def initial : RadicalStage := by
  let A := RatFunc ℂ
  let a : A := RatFunc.X
  letI : Fact (Irreducible (freshPolynomial a)) :=
    ⟨freshPolynomial_irreducible RatFunc.X_ne_zero⟩
  let N := AdjoinRoot (freshPolynomial a)
  letI : Field N := AdjoinRoot.instField
  letI : CharZero N := charZero_of_injective_ringHom (algebraMap (RatFunc A) N).injective
  letI : FiniteDimensional (RatFunc A) N := (freshPolynomial_monic a).finite_adjoinRoot
  exact
    { K := RatFunc A
      L := N
      fieldK := inferInstance
      fieldL := inferInstance
      charK := inferInstance
      charL := inferInstance
      algebra := inferInstance
      finite := inferInstance
      generator := AdjoinRoot.root (freshPolynomial a)
      generates := IntermediateField.adjoin_root_eq_top _
      trace_zero := fresh_root_trace a }

def advance (S : RadicalStage) : RadicalStage := by
  letI : Fact (Irreducible (freshPolynomial (1 + S.generator))) :=
    ⟨freshPolynomial_irreducible S.shift_ne_zero⟩
  let N := AdjoinRoot (freshPolynomial (1 + S.generator))
  letI : FiniteDimensional (RatFunc S.K) (RatFunc S.L) := ratFunc_finite
  letI : FiniteDimensional (RatFunc S.L) N :=
    (freshPolynomial_monic (1 + S.generator)).finite_adjoinRoot
  letI : Field N := AdjoinRoot.instField
  letI : CharZero N := charZero_of_injective_ringHom (algebraMap (RatFunc S.L) N).injective
  letI : FiniteDimensional (RatFunc S.K) N :=
    FiniteDimensional.trans (RatFunc S.K) (RatFunc S.L) N
  exact
    { K := RatFunc S.K
      L := N
      fieldK := inferInstance
      fieldL := inferInstance
      charK := inferInstance
      charL := inferInstance
      algebra := inferInstance
      finite := inferInstance
      generator := AdjoinRoot.root (freshPolynomial (1 + S.generator))
      generates := radical_step_generator S.generator S.generates S.trace_zero
      trace_zero := radical_step_trace S.generator }

lemma initial_finrank : Module.finrank initial.K initial.L = 2 :=
  fresh_root_finrank (RatFunc.X : RatFunc ℂ)

lemma advance_finrank (S : RadicalStage) :
    Module.finrank S.advance.K S.advance.L = 2 * Module.finrank S.K S.L := by
  letI : Fact (Irreducible (freshPolynomial (1 + S.generator))) :=
    ⟨freshPolynomial_irreducible S.shift_ne_zero⟩
  exact radical_step_finrank S.generator

end RadicalStage

def radicalTower : ℕ → RadicalStage
  | 0 => RadicalStage.initial
  | n + 1 => (radicalTower n).advance

/-- At depth n there are n+2 independent coordinate variables and exactly 2^(n+1) sheets. -/
theorem radicalTower_finrank (n : ℕ) :
    Module.finrank (radicalTower n).K (radicalTower n).L = 2 ^ (n + 1) := by
  induction n with
  | zero => exact RadicalStage.initial_finrank
  | succ n ih =>
      change Module.finrank (radicalTower n).advance.K (radicalTower n).advance.L = _
      calc
        _ = 2 * 2 ^ (n + 1) := by rw [RadicalStage.advance_finrank, ih]
        _ = 2 ^ (n + 1) * 2 := Nat.mul_comm _ _
        _ = 2 ^ (n + 1 + 1) := (pow_succ 2 (n + 1)).symm

/-- Exact algebraic degree of the concrete radical describing the genuine wavefront. -/
theorem radicalTower_minimal_degree (n : ℕ) :
    (minpoly (radicalTower n).K (radicalTower n).generator).natDegree = 2 ^ (n + 1) := by
  rw [primitive_natDegree (radicalTower n).generates, radicalTower_finrank]

/-- Every nonzero polynomial equation for the same branch has at least this degree. -/
theorem radicalTower_annihilator_degree (n : ℕ)
    (p : (radicalTower n).K[X]) (hp : p ≠ 0)
    (hroot : aeval (radicalTower n).generator p = 0) :
    2 ^ (n + 1) ≤ p.natDegree := by
  rw [← radicalTower_minimal_degree n]
  exact Polynomial.natDegree_le_of_dvd
    (minpoly.dvd (radicalTower n).K (radicalTower n).generator hroot) hp

end VistalDegreeChallenge
end

/- SOURCE MODULE: Geometry -/
/-! Elementary metric calculations for the explicit cubical corridor. -/

noncomputable section
namespace VistalDegreeChallenge

def norm2 (x y : ℝ) : ℝ := Real.sqrt (x ^ 2 + y ^ 2)

lemma norm2_nonneg (x y : ℝ) : 0 ≤ norm2 x y := Real.sqrt_nonneg _

lemma norm2_sq (x y : ℝ) : norm2 x y ^ 2 = x ^ 2 + y ^ 2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

lemma norm2_pos {x y : ℝ} (hx : 0 < x) : 0 < norm2 x y := by
  apply Real.sqrt_pos.2
  nlinarith [sq_nonneg y]

lemma dot_le_norm2 (a b c d : ℝ) :
    a * c + b * d ≤ norm2 a b * norm2 c d := by
  have hn := mul_nonneg (norm2_nonneg a b) (norm2_nonneg c d)
  have hid : (norm2 a b * norm2 c d) ^ 2 - (a * c + b * d) ^ 2 =
      (a * d - b * c) ^ 2 := by
    rw [mul_pow, norm2_sq, norm2_sq]
    ring
  nlinarith [sq_nonneg (a * d - b * c)]

lemma norm2_triangle (a b c d : ℝ) :
    norm2 (a + c) (b + d) ≤ norm2 a b + norm2 c d := by
  have hdot := dot_le_norm2 a b c d
  have h1 := norm2_sq a b
  have h2 := norm2_sq c d
  have h3 := norm2_sq (a + c) (b + d)
  have hn1 := norm2_nonneg a b
  have hn2 := norm2_nonneg c d
  have hn3 := norm2_nonneg (a + c) (b + d)
  nlinarith

lemma norm2_scale {s : ℝ} (hs : 0 ≤ s) (a b : ℝ) :
    norm2 (s * a) (s * b) = s * norm2 a b := by
  have h1 := norm2_sq (s * a) (s * b)
  have h2 := norm2_sq a b
  have h3 : (s * norm2 a b) ^ 2 = (s * a) ^ 2 + (s * b) ^ 2 := by
    rw [mul_pow, h2]
    ring
  have hn1 := norm2_nonneg (s * a) (s * b)
  have hn2 := mul_nonneg hs (norm2_nonneg a b)
  nlinarith

/-- Folding a normal two-plane to its radial half-line does not increase a segment. -/
theorem radial_fold_nonexpanding (a b c d w : ℝ) :
    Real.sqrt ((norm2 a b - norm2 c d) ^ 2 + w) ≤
      Real.sqrt ((a - c) ^ 2 + (b - d) ^ 2 + w) := by
  apply Real.sqrt_le_sqrt
  have hdot := dot_le_norm2 a b c d
  have h1 := norm2_sq a b
  have h2 := norm2_sq c d
  nlinarith

/-- Endpoint-capped folding maps the whole new cube into the required finite collar. -/
theorem capped_radial_fold_nonexpanding (a b c d r w : ℝ) :
    Real.sqrt ((min (norm2 a b) r - min (norm2 c d) r) ^ 2 + w) ≤
      Real.sqrt ((a - c) ^ 2 + (b - d) ^ 2 + w) := by
  have hc : |min (norm2 a b) r - min (norm2 c d) r| ≤
      |norm2 a b - norm2 c d| := by
    simpa using abs_min_sub_min_le_max (norm2 a b) r (norm2 c d) r
  have hsq : (min (norm2 a b) r - min (norm2 c d) r) ^ 2 ≤
      (norm2 a b - norm2 c d) ^ 2 := by
    simpa only [sq_abs] using
      (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).2 hc
  exact (Real.sqrt_le_sqrt (add_le_add_left hsq w)).trans
    (radial_fold_nonexpanding a b c d w)

theorem capped_radial_fold_range {r : ℝ} (hr : 0 ≤ r) (a b : ℝ) :
    0 ≤ min (norm2 a b) r ∧ min (norm2 a b) r ≤ r := by
  exact ⟨le_min (norm2_nonneg _ _) hr, min_le_right _ _⟩

theorem capped_radial_section_inverse {r ρ : ℝ} (hr : 0 < r)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ r) (a b : ℝ) (hendpoint : norm2 a b = r) :
    min (norm2 ((ρ / r) * a) ((ρ / r) * b)) r = ρ := by
  rw [norm2_scale (div_nonneg hρ0 hr.le), hendpoint,
    div_mul_cancel₀ _ (ne_of_gt hr), min_eq_left hρ1]

/-- A radial section is exactly isometric along a fixed ray. -/
theorem radial_section_exact (a b s t : ℝ) :
    norm2 ((s - t) * a) ((s - t) * b) = |s - t| * norm2 a b := by
  have h1 := norm2_sq ((s - t) * a) ((s - t) * b)
  have h2 := norm2_sq a b
  have h3 : (|s - t| * norm2 a b) ^ 2 =
      ((s - t) * a) ^ 2 + ((s - t) * b) ^ 2 := by
    rw [mul_pow, sq_abs, h2]
    ring
  have hn1 := norm2_nonneg ((s - t) * a) ((s - t) * b)
  have hn2 := mul_nonneg (abs_nonneg (s - t)) (norm2_nonneg a b)
  nlinarith

/-- Canonical ray sections remain inside the original coordinate rectangle. -/
theorem ray_section_in_cube {a b s : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ s * a ∧ s * a ≤ 1 ∧ 0 ≤ s * b ∧ s * b ≤ 1 := by
  have hsa : s * a ≤ a := by nlinarith
  have hsb : s * b ≤ b := by nlinarith
  exact ⟨mul_nonneg hs0 ha0, hsa.trans ha1,
    mul_nonneg hs0 hb0, hsb.trans hb1⟩

def reverseFoldScale (r t : ℝ) : ℝ := (t * (1 + r) - 1) / r

theorem reverse_fold_before {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t)
    (hcut : t ≤ 1 / (1 + r)) :
    0 ≤ t * (1 + r) ∧ t * (1 + r) ≤ 1 := by
  constructor
  · exact mul_nonneg ht (by linarith)
  · exact (le_div_iff₀ (by linarith : 0 < 1 + r)).1 hcut

theorem reverse_fold_after {r t : ℝ} (hr : 0 < r)
    (hcut : 1 / (1 + r) ≤ t) (ht : t ≤ 1) :
    0 ≤ reverseFoldScale r t ∧ reverseFoldScale r t ≤ 1 ∧
      1 + reverseFoldScale r t * r = t * (1 + r) := by
  have hcross : 1 ≤ t * (1 + r) :=
    (div_le_iff₀ (by linarith : 0 < 1 + r)).1 hcut
  have hr0 : r ≠ 0 := ne_of_gt hr
  unfold reverseFoldScale
  refine ⟨div_nonneg (by linarith) hr.le, ?_, ?_⟩
  · apply (div_le_iff₀ hr).2
    nlinarith
  · field_simp [hr0]
    ring

/-- On the collar part the piecewise inverse fold preserves the exact normal length. -/
theorem reverse_fold_normal_length {r : ℝ} (hr : 0 < r)
    (a b s t : ℝ) (hendpoint : norm2 a b = r) :
    norm2 ((reverseFoldScale r s - reverseFoldScale r t) * a)
      ((reverseFoldScale r s - reverseFoldScale r t) * b) =
      |s - t| * (1 + r) := by
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hdiff : reverseFoldScale r s - reverseFoldScale r t =
      (s - t) * (1 + r) / r := by
    unfold reverseFoldScale
    field_simp [hr0]
    ring
  rw [radial_section_exact, hdiff, hendpoint, abs_div, abs_mul,
    abs_of_pos hr, abs_of_pos (by linarith : 0 < 1 + r)]
  field_simp [hr0] <;> ring

theorem retained_coordinate_bounds {a t : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ t * a ∧ t * a ≤ 1 := by
  constructor
  · exact mul_nonneg ht0 ha0
  · nlinarith

def radius (x y : ℝ) : List ℝ → ℝ
  | [] => norm2 x y
  | a :: as => norm2 (1 + radius x y as) a

lemma radius_nonneg (x y : ℝ) (ys : List ℝ) : 0 ≤ radius x y ys := by
  cases ys <;> exact norm2_nonneg _ _

lemma radius_pos_of_x_pos {x y : ℝ} (hx : 0 < x) (ys : List ℝ) :
    0 < radius x y ys := by
  cases ys with
  | nil => exact norm2_pos hx
  | cons a as =>
      apply norm2_pos
      linarith [radius_nonneg x y as]

/-- A position in one transverse cube; retained coordinates specify its index. -/
structure CorridorPosition where
  retained : List ℝ
  x : ℝ
  y : ℝ

def CorridorPosition.Valid (p : CorridorPosition) : Prop :=
  (∀ a ∈ p.retained, 0 ≤ a ∧ a ≤ 1) ∧
    0 ≤ p.x ∧ p.x ≤ 1 ∧ 0 ≤ p.y ∧ p.y ≤ 1

/-- Reverse every fold with its actual crossing time, rather than drawing a ray to
the virtual endpoint outside a unit cube. -/
def unfoldedPosition (x y : ℝ) : List ℝ → ℝ → CorridorPosition
  | [], t => ⟨[], t * x, t * y⟩
  | a :: as, t => by
      classical
      exact if t * (1 + radius x y as) ≤ 1 then
        ⟨[], t * (1 + radius x y as), t * a⟩
      else
        let p := unfoldedPosition x y as (reverseFoldScale (radius x y as) t)
        ⟨t * a :: p.retained, p.x, p.y⟩

theorem unfoldedPosition_zero (x y : ℝ) (ys : List ℝ) :
    unfoldedPosition x y ys 0 = ⟨[], 0, 0⟩ := by
  cases ys <;> simp [unfoldedPosition]

theorem unfoldedPosition_one {x y : ℝ} (hx : 0 < x) (ys : List ℝ) :
    unfoldedPosition x y ys 1 = ⟨ys, x, y⟩ := by
  induction ys with
  | nil => simp [unfoldedPosition]
  | cons a as ih =>
      have hr := radius_pos_of_x_pos (y := y) hx as
      have hcut : ¬ (1 : ℝ) + radius x y as ≤ 1 := by linarith
      have hs : reverseFoldScale (radius x y as) 1 = 1 := by
        unfold reverseFoldScale
        field_simp [ne_of_gt hr]
        ring
      simp only [unfoldedPosition, if_neg hcut, hs, ih, one_mul]

/-- The complete recursively reconstructed path stays in actual unit cubes. -/
theorem unfoldedPosition_valid {x y : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (ys : List ℝ)
    (hys : ∀ a ∈ ys, 0 ≤ a ∧ a ≤ 1) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (unfoldedPosition x y ys t).Valid := by
  induction ys generalizing t with
  | nil =>
      have hx := retained_coordinate_bounds hx0.le hx1 ht0 ht1
      have hy := retained_coordinate_bounds hy0 hy1 ht0 ht1
      exact ⟨fun _ ha => False.elim (List.not_mem_nil ha), hx.1, hx.2, hy.1, hy.2⟩
  | cons a as ih =>
      have ha := hys a (by simp)
      have has : ∀ a ∈ as, 0 ≤ a ∧ a ≤ 1 := by
        intro b hb
        exact hys b (by simp [hb])
      have hr := radius_pos_of_x_pos (y := y) hx0 as
      have hta := retained_coordinate_bounds ha.1 ha.2 ht0 ht1
      by_cases hcut : t * (1 + radius x y as) ≤ 1
      · simp only [unfoldedPosition, if_pos hcut, CorridorPosition.Valid]
        exact ⟨by simp, mul_nonneg ht0 (by linarith), hcut, hta.1, hta.2⟩
      · have hcut' : 1 / (1 + radius x y as) ≤ t := by
          apply (div_le_iff₀ (by linarith : 0 < 1 + radius x y as)).2
          linarith
        have hscale := reverse_fold_after hr hcut' ht1
        have hrec := ih has (reverseFoldScale (radius x y as) t) hscale.1 hscale.2.1
        simp only [unfoldedPosition, if_neg hcut, CorridorPosition.Valid]
        refine ⟨?_, hrec.2⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact hta
        · exact hrec.1 b hb

lemma norm2_le_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    norm2 x y ≤ x + y := by
  have hs := norm2_sq x y
  have hn := norm2_nonneg x y
  nlinarith [mul_nonneg hx hy]

/-- The whole positive graph lies strictly inside the height coordinate of the terminal cube. -/
theorem radius_bound {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hy0 : 0 ≤ y) (hy1 : y < 1) (ys : List ℝ)
    (hys : ∀ a ∈ ys, 0 ≤ a ∧ a < 1) :
    radius x y ys < 2 * ((ys.length : ℝ) + 1) := by
  induction ys with
  | nil =>
      have h := norm2_le_add hx0 hy0
      simp only [radius, List.length_nil, Nat.cast_zero]
      linarith
  | cons a as ih =>
      have ha := hys a (by simp)
      have has : ∀ a ∈ as, 0 ≤ a ∧ a < 1 := by
        intro b hb
        exact hys b (by simp [hb])
      have hrec := ih has
      have h := norm2_le_add
        (show 0 ≤ 1 + radius x y as by linarith [radius_nonneg x y as]) ha.1
      simp only [radius, List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith

def edgeCost (b c r z u : ℝ) : ℝ := norm2 b (u + c) + norm2 r (z - u)

def crossing (b c r z : ℝ) : ℝ := (b * z - c * r) / (b + r)

lemma edgeCost_lower (b c r z u : ℝ) :
    norm2 (b + r) (z + c) ≤ edgeCost b c r z u := by
  have h := norm2_triangle b (u + c) r (z - u)
  have heq : (u + c) + (z - u) = z + c := by ring
  simpa only [heq, edgeCost] using h

theorem crossing_nonneg_iff {b c r z : ℝ} (hb : 0 < b) (hr : 0 ≤ r) :
    0 ≤ crossing b c r z ↔ c * r ≤ b * z := by
  unfold crossing
  rw [le_div_iff₀ (by linarith : 0 < b + r)]
  constructor <;> intro h <;> nlinarith

theorem crossing_le_height {b c r z : ℝ}
    (hb : 0 < b) (hc : 0 ≤ c) (hr : 0 ≤ r) (hz : 0 ≤ z) :
    crossing b c r z ≤ z := by
  unfold crossing
  apply (div_le_iff₀ (by linarith : 0 < b + r)).2
  nlinarith [mul_nonneg hc hr, mul_nonneg hr hz]

theorem edgeCost_at_crossing {b c r z : ℝ} (hb : 0 < b) (hr : 0 ≤ r) :
    edgeCost b c r z (crossing b c r z) = norm2 (b + r) (z + c) := by
  have hbr : 0 < b + r := by linarith
  have hbr0 : b + r ≠ 0 := ne_of_gt hbr
  have hfirst : crossing b c r z + c = (b / (b + r)) * (z + c) := by
    unfold crossing
    field_simp [hbr0]
    ring
  have hsecond : z - crossing b c r z = (r / (b + r)) * (z + c) := by
    unfold crossing
    field_simp [hbr0]
    ring
  have hbscale : b = (b / (b + r)) * (b + r) := by field_simp [hbr0]
  have hrscale : r = (r / (b + r)) * (b + r) := by field_simp [hbr0]
  unfold edgeCost
  rw [hfirst, hsecond]
  conv_lhs =>
    arg 1
    arg 1
    rw [hbscale]
  conv_lhs =>
    arg 2
    arg 1
    rw [hrscale]
  rw [norm2_scale (div_nonneg hb.le hbr.le), norm2_scale (div_nonneg hr hbr.le)]
  field_simp [hbr0]

/-- When the unconstrained crossing lies below the shared edge, its lower endpoint minimizes. -/
theorem edgeCost_min_at_zero {b c r z : ℝ}
    (hb : 0 < b) (hc : 0 ≤ c) (hr : 0 < r) (hz : 0 ≤ z)
    (hside : b * z ≤ c * r) (u : ℝ) (hu : 0 ≤ u) :
    edgeCost b c r z 0 ≤ edgeCost b c r z u := by
  let a := norm2 b c
  let d := norm2 r z
  have ha : 0 < a := norm2_pos hb
  have hd : 0 < d := norm2_pos hr
  have ha2 : a ^ 2 = b ^ 2 + c ^ 2 := norm2_sq b c
  have hd2 : d ^ 2 = r ^ 2 + z ^ 2 := norm2_sq r z
  have hprod : (c * d) ^ 2 - (z * a) ^ 2 = (c * r) ^ 2 - (b * z) ^ 2 := by
    rw [mul_pow, mul_pow, hd2, ha2]
    ring
  have hangle : z * a ≤ c * d := by
    have hbz := mul_nonneg hb.le hz
    have hcr := mul_nonneg hc hr.le
    have hcd := mul_nonneg hc hd.le
    have hza := mul_nonneg hz ha.le
    have hs : (b * z) ^ 2 ≤ (c * r) ^ 2 := (sq_le_sq₀ hbz hcr).2 hside
    nlinarith
  have hfirst : a * (norm2 b (u + c) - a) ≥ c * u := by
    have h := dot_le_norm2 b c b (u + c)
    change _ ≤ a * _ at h
    nlinarith
  have hsecond : d * (norm2 r (z - u) - d) ≥ -(z * u) := by
    have h := dot_le_norm2 r z r (z - u)
    change _ ≤ d * _ at h
    nlinarith
  have hf := mul_le_mul_of_nonneg_left hfirst hd.le
  have hs := mul_le_mul_of_nonneg_left hsecond ha.le
  have hdiff := mul_nonneg hu (sub_nonneg.mpr hangle)
  have hab : 0 < a * d := mul_pos ha hd
  have hsum : 0 ≤ norm2 b (u + c) + norm2 r (z - u) - (a + d) := by
    nlinarith
  simp only [edgeCost, zero_add, sub_zero]
  change a + d ≤ _
  linarith

end VistalDegreeChallenge
end

/- SOURCE MODULE: Main -/
/-!
Concrete cube attachments and the combined metric/algebraic boundary certificate.
General CAT(0) convex gluing and analytic-germ interpretation are cited background.
-/

noncomputable section
open scoped BigOperators
open Polynomial

namespace VistalDegreeChallenge

/-- Coordinates of C_i: one height, i+1 retained y-coordinates, and the current x-coordinate. -/
structure CubePoint (i : ℕ) where
  height : ℝ
  tangent : Fin (i + 1) → ℝ
  normal : ℝ

def cubeSquaredDistance {i : ℕ} (p q : CubePoint i) : ℝ :=
  (p.height - q.height) ^ 2 +
    (∑ j, (p.tangent j - q.tangent j) ^ 2) + (p.normal - q.normal) ^ 2

def inCube {i : ℕ} (p : CubePoint i) : Prop :=
  0 ≤ p.height ∧ p.height ≤ 1 ∧
  (∀ j, 0 ≤ p.tangent j ∧ p.tangent j ≤ 1) ∧
  0 ≤ p.normal ∧ p.normal ≤ 1

def outgoingFace {i : ℕ} (z : ℝ) (ys : Fin (i + 1) → ℝ) : CubePoint i :=
  ⟨z, ys, 1⟩

def incomingFace {i : ℕ} (z : ℝ) (ys : Fin (i + 1) → ℝ) : CubePoint (i + 1) :=
  ⟨z, Fin.snoc ys 0, 0⟩

/-- The actual attaching map preserves the Euclidean metric on the full shared face. -/
theorem attachment_isometric {i : ℕ} (z z' : ℝ)
    (ys ys' : Fin (i + 1) → ℝ) :
    cubeSquaredDistance (outgoingFace z ys) (outgoingFace z' ys') =
      cubeSquaredDistance (incomingFace z ys) (incomingFace z' ys') := by
  simp [cubeSquaredDistance, outgoingFace, incomingFace, Fin.sum_univ_castSucc]

theorem attachment_in_cubes {i : ℕ} {z : ℝ} {ys : Fin (i + 1) → ℝ}
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hys : ∀ j, 0 ≤ ys j ∧ ys j ≤ 1) :
    inCube (outgoingFace z ys) ∧ inCube (incomingFace z ys) := by
  constructor
  · exact ⟨hz0, hz1, hys, by norm_num [outgoingFace], by norm_num [outgoingFace]⟩
  · refine ⟨hz0, hz1, ?_, by norm_num [incomingFace], by norm_num [incomingFace]⟩
    intro j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [incomingFace]
    · simpa [incomingFace] using hys j

def cubeDimensions (k : ℕ) : List ℕ := [3, 3] ++ (List.range (k + 1)).map (· + 3)

theorem cube_count (k : ℕ) : (cubeDimensions k).length = k + 3 := by
  simp [cubeDimensions]

theorem cube_max_dimension (k : ℕ) :
    k + 3 ∈ cubeDimensions k ∧ ∀ d ∈ cubeDimensions k, d ≤ k + 3 := by
  constructor
  · simp [cubeDimensions]
  · intro d hd
    simp only [cubeDimensions, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_range] at hd
    rcases hd with (rfl | rfl) | ⟨i, hi, rfl⟩ <;> omega

def boundaryHeight (x y : ℝ) (ys : List ℝ) : ℝ :=
  radius x y ys / (4 * ((ys.length : ℝ) + 2))

def sourceOffset (k : ℕ) : ℝ := 1 / (8 * ((k : ℝ) + 2))

lemma radius_positive {x y : ℝ} (hx : 0 < x) (ys : List ℝ) :
    0 < radius x y ys := by
  cases ys with
  | nil => exact norm2_pos hx
  | cons a as =>
      apply norm2_pos
      linarith [radius_nonneg x y as]

theorem graph_inside_cube {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hy0 : 0 ≤ y) (hy1 : y < 1) (ys : List ℝ)
    (hys : ∀ a ∈ ys, 0 ≤ a ∧ a < 1) :
    0 < boundaryHeight x y ys ∧ boundaryHeight x y ys < (1 / 2 : ℝ) := by
  have hn : 0 ≤ (ys.length : ℝ) := Nat.cast_nonneg _
  have hd : 0 < 4 * ((ys.length : ℝ) + 2) := by positivity
  constructor
  · exact div_pos (radius_positive hx0 ys) hd
  · apply (div_lt_iff₀ hd).2
    have hr := radius_bound hx0.le hx1 hy0 hy1 ys hys
    nlinarith

theorem boundary_source_equation (x y : ℝ) (ys : List ℝ) :
    (1 / 2 : ℝ) * boundaryHeight x y ys =
      sourceOffset ys.length * radius x y ys := by
  have hd : (ys.length : ℝ) + 2 ≠ 0 := by positivity
  unfold boundaryHeight sourceOffset
  field_simp [hd]
  ring

theorem source_offset_positive (k : ℕ) : 0 < sourceOffset k := by
  unfold sourceOffset
  positivity

/-- The rational source coordinates have perpendicular distance exactly one half. -/
theorem rational_source_normal_distance : norm2 (3 / 10) (2 / 5) = (1 / 2 : ℝ) := by
  have hs := norm2_sq (3 / 10) (2 / 5)
  have hn := norm2_nonneg (3 / 10) (2 / 5)
  nlinarith

theorem boundary_crossing_zero (x y : ℝ) (ys : List ℝ) :
    crossing (1 / 2) (sourceOffset ys.length) (radius x y ys)
      (boundaryHeight x y ys) = 0 := by
  unfold crossing
  rw [boundary_source_equation, sub_self, zero_div]

/-- Every point strictly above the graph crosses the relative interior of the shared edge. -/
theorem above_boundary_crossing {x y z : ℝ} (hx : 0 < x) (ys : List ℝ)
    (hz0 : 0 ≤ z) (hz1 : z < 1) (habove : boundaryHeight x y ys < z) :
    0 < crossing (1 / 2) (sourceOffset ys.length) (radius x y ys) z ∧
      crossing (1 / 2) (sourceOffset ys.length) (radius x y ys) z < 1 := by
  have hr := radius_positive (y := y) hx ys
  have hc := source_offset_positive ys.length
  have heq := boundary_source_equation x y ys
  constructor
  · unfold crossing
    apply div_pos
    · nlinarith
    · linarith
  · exact (crossing_le_height (by norm_num) hc.le hr.le hz0).trans_lt hz1

/-- At or below the graph, the source-edge lower endpoint is an exact minimizer. -/
theorem below_boundary_minimizer {x y z : ℝ} (hx : 0 < x) (ys : List ℝ)
    (hz0 : 0 ≤ z) (hbelow : z ≤ boundaryHeight x y ys) (t : ℝ) (ht : 0 ≤ t) :
    edgeCost (1 / 2) (sourceOffset ys.length) (radius x y ys) z 0 ≤
      edgeCost (1 / 2) (sourceOffset ys.length) (radius x y ys) z t := by
  apply edgeCost_min_at_zero (by norm_num) (source_offset_positive _).le
    (radius_positive (y := y) hx ys) hz0 ?_ t ht
  have heq := boundary_source_equation x y ys
  nlinarith

/-- The new geometric and algebraic certificates for every member of the cube family. -/
theorem explicit_vistal_certificate (k : ℕ) :
    (cubeDimensions k).length = k + 3 ∧
    (k + 3 ∈ cubeDimensions k ∧ ∀ d ∈ cubeDimensions k, d ≤ k + 3) ∧
    (minpoly (radicalTower k).K (radicalTower k).generator).natDegree = 2 ^ (k + 1) ∧
    (∀ p : (radicalTower k).K[X], p ≠ 0 →
      aeval (radicalTower k).generator p = 0 → 2 ^ (k + 1) ≤ p.natDegree) := by
  exact ⟨cube_count k, cube_max_dimension k, radicalTower_minimal_degree k,
    radicalTower_annihilator_degree k⟩

theorem degrees_unbounded (bound : ℕ) :
    ∃ k, bound < (minpoly (radicalTower k).K (radicalTower k).generator).natDegree := by
  refine ⟨bound, ?_⟩
  rw [radicalTower_minimal_degree]
  have h := Nat.lt_two_pow_self (n := bound + 1)
  omega

end VistalDegreeChallenge
end
