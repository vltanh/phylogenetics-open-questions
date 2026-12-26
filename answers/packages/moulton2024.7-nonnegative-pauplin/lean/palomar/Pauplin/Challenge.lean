import Mathlib

/-! Theorem-free definitions copied literally into the independent Palomar files. -/
namespace PauplinChallenge
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

abbrev Taxon (n : ℕ) := Fin (n + 1)
abbrev Pair (n : ℕ) := {p : Taxon n × Taxon n // p.1 < p.2}

def nextTaxon {n : ℕ} (x : Taxon n) : Taxon n :=
  ⟨if x.val < n then x.val + 1 else 0, by split_ifs <;> omega⟩

def prevTaxon {n : ℕ} (x : Taxon n) : Taxon n :=
  ⟨if x.val = 0 then n else x.val - 1, by split_ifs <;> omega⟩

def separation {n : ℕ} (a b x y : Taxon n) : ℝ :=
  if a ≤ x ∧ x ≤ b then (if a ≤ y ∧ y ≤ b then 0 else 1)
  else (if a ≤ y ∧ y ≤ b then 1 else 0)

noncomputable def pairVector {n : ℕ} (x y : Taxon n) : Pair n → ℝ :=
  fun e => if (e.val.1 = x ∧ e.val.2 = y) ∨
    (e.val.1 = y ∧ e.val.2 = x) then 1 else 0

noncomputable def cutMap {n : ℕ} {S : Type*} [Fintype S]
    (a b : S → Taxon n) : (Pair n → ℝ) →ₗ[ℝ] (S → ℝ) where
  toFun t s := ∑ e, separation (a s) (b s) e.val.1 e.val.2 * t e
  map_add' u v := by ext s; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c u := by ext s; simp [mul_left_comm, Finset.mul_sum]

noncomputable def indexMap {n : ℕ} {S : Type*} [Fintype S]
    (a b : S → Taxon n) : (Pair n → ℝ) →ₗ[ℝ] (S × Taxon n → ℝ) where
  toFun t p := (1 / 2 : ℝ) * ∑ e,
    separation (a p.1) (b p.1) e.val.1 e.val.2 * t e *
      ((if e.val.1 = p.2 then 1 else 0) + (if e.val.2 = p.2 then 1 else 0))
  map_add' u v := by
    ext p
    simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
    <;> ring
  map_smul' c u := by
    ext p; simp [mul_left_comm, mul_assoc, Finset.mul_sum] <;> ring

/-- Original nested right-inverse formula, before compressing its row sums. -/
noncomputable def sourceIndex {n : ℕ} {S : Type*} [Fintype S]
    (a b : S → Taxon n) (R : S → Pair n → ℝ) : S × Taxon n → ℝ :=
  fun p => (1/2 : ℝ) * ∑ e, ∑ j,
    separation (a p.1) (b p.1) e.val.1 e.val.2 * R j e *
      ((if e.val.1=p.2 then 1 else 0)+(if e.val.2=p.2 then 1 else 0))

noncomputable def cycleWeights (n : ℕ) : Pair n → ℝ :=
  ∑ x : Taxon n, (1 / 2 : ℝ) • pairVector x (nextTaxon x)

noncomputable def extractionColumn {n : ℕ} (a b : Taxon n) : Pair n → ℝ :=
  (1 / 2 : ℝ) • (pairVector a (nextTaxon b) + pairVector (prevTaxon a) b -
    pairVector a b - pairVector (prevTaxon a) (nextTaxon b))

section Linear
variable {E S I : Type*} [Fintype E] [Fintype S] [Fintype I]

/-- A right inverse is represented by its columns. -/
def RightInverse (M : (E → ℝ) →ₗ[ℝ] (S → ℝ)) (R : S → E → ℝ) : Prop :=
  ∀ s, M (R s) = Pi.single s 1

noncomputable def rowSums (R : S → E → ℝ) : E → ℝ := ∑ s, R s

noncomputable def correctedInverse (R : S → E → ℝ) (t : E → ℝ) (j : S) : S → E → ℝ :=
  fun s => R s + if s = j then t - rowSums R else 0

def Feasible (M : (E → ℝ) →ₗ[ℝ] (S → ℝ))
    (B : (E → ℝ) →ₗ[ℝ] (I → ℝ)) (t : E → ℝ) : Prop :=
  M t = (fun _ => 1) ∧ ∀ i, 0 ≤ B t i

def ForcedZero (M : (E → ℝ) →ₗ[ℝ] (S → ℝ))
    (B : (E → ℝ) →ₗ[ℝ] (I → ℝ)) (i : I) : Prop :=
  ∀ t, Feasible M B t → B t i = 0

noncomputable def forcedMap (M : (E → ℝ) →ₗ[ℝ] (S → ℝ))
    (B : (E → ℝ) →ₗ[ℝ] (I → ℝ)) :
    (E → ℝ) →ₗ[ℝ] ({i // ForcedZero M B i} → ℝ) where
  toFun t i := B t i.val
  map_add' u v := by ext i; simp
  map_smul' c u := by ext i; simp

noncomputable def faceMap (M : (E → ℝ) →ₗ[ℝ] (S → ℝ))
    (B : (E → ℝ) →ₗ[ℝ] (I → ℝ)) := M.prod (forcedMap M B)

noncomputable def feasibleDirections (M : (E → ℝ) →ₗ[ℝ] (S → ℝ))
    (B : (E → ℝ) →ₗ[ℝ] (I → ℝ)) : Submodule ℝ (I → ℝ) :=
  Submodule.span ℝ {v | ∃ t u, Feasible M B t ∧ Feasible M B u ∧ v = B t - B u}

end Linear
end
end PauplinChallenge

namespace PauplinChallenge
open scoped BigOperators
open Module

section Linear
variable {E S I : Type*} [Fintype E] [Fintype S] [Fintype I]
variable (M : (E → ℝ) →ₗ[ℝ] (S → ℝ))
variable (B : (E → ℝ) →ₗ[ℝ] (I → ℝ))

/-- Paper Lemma 2.1, forward implication. -/
theorem rowSums_constraint (R : S → E → ℝ) (hR : RightInverse M R) :
    M (rowSums R) = (fun _ => 1) := by
  sorry

/-- Paper Lemma 2.1, constructive converse. -/
theorem correctedInverse_spec (R : S → E → ℝ) (hR : RightInverse M R)
    (t : E → ℝ) (ht : M t = (fun _ => 1)) (j : S) :
    RightInverse M (correctedInverse R t j) ∧
      rowSums (correctedInverse R t j) = t := by
  sorry

/-- All attainable indices, not merely an inclusion. -/
theorem attainable_iff [Nonempty S] (R0 : S → E → ℝ) (hR0 : RightInverse M R0)
    (g : I → ℝ) :
    (∃ R, RightInverse M R ∧ B (rowSums R) = g) ↔
      ∃ t, M t = (fun _ => 1) ∧ B t = g := by
  sorry

/-- The attainable image is a translate of B(ker M). -/
theorem image_translate (t0 : E → ℝ) (ht0 : M t0 = (fun _ => 1))
    (g : I → ℝ) :
    (∃ t, M t = (fun _ => 1) ∧ B t = g) ↔
      g - B t0 ∈ M.ker.map B := by
  sorry

/-- Rank-nullity in the form needed for both parameter counts. -/
theorem image_kernel_dimension {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]
    (A : (E → ℝ) →ₗ[ℝ] V) (C : (E → ℝ) →ₗ[ℝ] W)
    (hker : C.ker ≤ A.ker) :
    finrank ℝ (A.ker.map C) = finrank ℝ C.range - finrank ℝ A.range := by
  sorry

/-- Classical finite averaging: positive simultaneously at every unforced coordinate. -/
theorem strict_feasible_exists (hfeas : ∃ t, Feasible M B t) :
    ∃ t, Feasible M B t ∧ ∀ i, ¬ForcedZero M B i → 0 < B t i := by
  sorry

/-- A finite nonnegative vector admits a small step in any direction vanishing at its zeros. -/
theorem small_positive_step (g d : I → ℝ) (hg : ∀ i, 0 ≤ g i)
    (hz : ∀ i, g i = 0 → d i = 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i, 0 ≤ g i + ε * d i := by
  sorry

/-- The direction of the nonnegative image is determined exactly by its forced zeros. -/
theorem feasibleDirections_eq (hfeas : ∃ t, Feasible M B t) :
    feasibleDirections M B = (faceMap M B).ker.map B := by
  sorry

/-- Paper Theorem 4.2: the exact nonnegative affine parameter count. -/
theorem nonnegative_dimension (hfeas : ∃ t, Feasible M B t)
    (hker : B.ker ≤ M.ker) :
    finrank ℝ (feasibleDirections M B) =
      finrank ℝ B.range - finrank ℝ (faceMap M B).range := by
  sorry

/-- A right inverse gives full row rank, including the exact finite rank. -/
theorem rightInverse_range_finrank (R : S → E → ℝ) (hR : RightInverse M R) :
    finrank ℝ M.range = Fintype.card S := by
  sorry

/-- Paper Theorem 3.1, the full affine parameter count. -/
theorem full_dimension (R : S → E → ℝ) (hR : RightInverse M R)
    (hker : B.ker ≤ M.ker) :
    finrank ℝ (M.ker.map B) = finrank ℝ B.range - Fintype.card S := by
  sorry

end Linear
end PauplinChallenge

namespace PauplinChallenge
open scoped BigOperators
open Module

section Intervals
variable {n : ℕ} {S : Type*} [Fintype S]
variable (a b : S → Taxon n)

/-- The source-paper formula depends on a right inverse only through R*1. -/
theorem sourceIndex_eq (R : S → Pair n → ℝ) :
    sourceIndex a b R = indexMap a b (rowSums R) := by
  sorry

lemma separation_nonneg (a b x y : Taxon n) : 0 ≤ separation a b x y := by
  sorry

lemma separation_symm (a b x y : Taxon n) :
    separation a b x y = separation a b y x := by
  sorry

lemma pairVector_symm (x y : Taxon n) : pairVector x y = pairVector y x := by
  sorry

lemma pairVector_self (x : Taxon n) : pairVector x x = 0 := by
  sorry

/-- Literal finite-pair summation, including a zero diagonal. -/
lemma cut_pairVector (x y : Taxon n) (s : S) :
    cutMap a b (pairVector x y) s = separation (a s) (b s) x y := by
  sorry

/-- The standard circular four-point extraction identity, proved arithmetically. -/
lemma interval_extraction_identity (u v c d : Taxon n)
    (huv : u ≤ v) (hv : v.val < n) (hcd : c ≤ d) (hd : d.val < n) :
    (1/2 : ℝ) * (separation u v c (nextTaxon d) +
      separation u v (prevTaxon c) d - separation u v c d -
      separation u v (prevTaxon c) (nextTaxon d)) =
        if u = c ∧ v = d then 1 else 0 := by
  sorry

/-- An interval has exactly the two displayed cyclic boundary crossings. -/
lemma interval_cycle_boundaries (u v x : Taxon n)
    (huv : u ≤ v) (hv : v.val < n) :
    separation u v x (nextTaxon x) =
      (if x = prevTaxon u then 1 else 0) + (if x = v then 1 else 0) := by
  sorry

/-- No full-rank hypothesis is assumed: explicit columns prove it. -/
theorem circular_rightInverse
    (hab : ∀ s, a s ≤ b s) (hbn : ∀ s, (b s).val < n)
    (hinj : Function.Injective (fun s => (a s,b s))) :
    RightInverse (cutMap a b) (fun s => extractionColumn (a s) (b s)) := by
  sorry

/-- Half of a witnessing cycle is feasible for every circular subsystem. -/
theorem cycleWeights_constraint (hab : ∀ s, a s ≤ b s)
    (hbn : ∀ s, (b s).val < n) :
    cutMap a b (cycleWeights n) = (fun _ => 1) := by
  sorry

lemma cycleWeights_nonneg (e : Pair n) : 0 ≤ cycleWeights n e := by
  sorry

/-- Nonnegative pair coefficients give nonnegative index coefficients. -/
theorem indexMap_nonneg (t : Pair n → ℝ) (ht : ∀ e, 0 ≤ t e) :
    ∀ p, 0 ≤ indexMap a b t p := by
  sorry

/-- Completeness is an exact factorization, for signed coefficients too. -/
theorem indexMap_complete (t : Pair n → ℝ) (s : S) :
    (∑ x, indexMap a b t (s,x)) = cutMap a b t s := by
  sorry

lemma indexMap_ker_le : (indexMap a b).ker ≤ (cutMap a b).ker := by
  sorry

/-- Paper Theorem 2.4: every nonempty circular system admits a nonnegative Pauplin index. -/
theorem circular_nonnegative_exists [Nonempty S]
    (hab : ∀ s, a s ≤ b s) (hbn : ∀ s, (b s).val < n)
    (hinj : Function.Injective (fun s => (a s,b s))) :
    ∃ R, RightInverse (cutMap a b) R ∧
      rowSums R = cycleWeights n ∧
      (∀ p, 0 ≤ indexMap a b (rowSums R) p) ∧
      (∀ s, ∑ x, indexMap a b (rowSums R) (s,x) = 1) := by
  sorry

/-- Paper Theorem 3.1 in the literal circular split model. -/
theorem circular_full_dimension (hab : ∀ s, a s ≤ b s)
    (hbn : ∀ s, (b s).val < n)
    (hinj : Function.Injective (fun s => (a s,b s))) :
    finrank ℝ ((cutMap a b).ker.map (indexMap a b)) =
      finrank ℝ (indexMap a b).range - Fintype.card S := by
  sorry

/-- Paper Theorem 4.2, without a feasibility hypothesis in the circular case. -/
theorem circular_nonnegative_dimension (hab : ∀ s, a s ≤ b s)
    (hbn : ∀ s, (b s).val < n) :
    finrank ℝ (feasibleDirections (cutMap a b) (indexMap a b)) =
      finrank ℝ (indexMap a b).range -
        finrank ℝ (faceMap (cutMap a b) (indexMap a b)).range := by
  sorry

/-- All singleton splits recover every pair coefficient. -/
lemma singleton_recovery (e : Pair n) (s : S)
    (hsep : ∀ u v, separation (a s) (b s) u v =
      separation e.val.1 e.val.1 u v) (t : Pair n → ℝ) :
    indexMap a b t (s,e.val.2) = t e / 2 := by
  sorry

/-- Literal all-singletons specialization; no injectivity conclusion is assumed. -/
theorem singleton_index_injective
    (hsingle : ∀ x : Taxon n, ∃ s, ∀ u v,
      separation (a s) (b s) u v = separation x x u v) :
    Function.Injective (indexMap a b) := by
  sorry

/-- If every singleton split is present, nonnegativity is exactly t >= 0. -/
theorem singleton_nonnegative_iff
    (hsingle : ∀ x : Taxon n, ∃ s, ∀ u v,
      separation (a s) (b s) u v = separation x x u v) (t : Pair n → ℝ) :
    (∀ p, 0 ≤ indexMap a b t p) ↔ ∀ e, 0 ≤ t e := by
  sorry

/-- Paper Corollary 3.3: p-s parameters when all singleton splits occur. -/
theorem singleton_full_dimension
    (hab : ∀ s, a s ≤ b s) (hbn : ∀ s, (b s).val < n)
    (hinj : Function.Injective (fun s => (a s,b s)))
    (hsingle : ∀ x : Taxon n, ∃ s, ∀ u v,
      separation (a s) (b s) u v = separation x x u v) :
    finrank ℝ ((cutMap a b).ker.map (indexMap a b)) =
      Fintype.card (Pair n) - Fintype.card S := by
  sorry

end Intervals
end PauplinChallenge
