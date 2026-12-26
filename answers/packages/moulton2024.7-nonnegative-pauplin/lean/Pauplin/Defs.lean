import Mathlib

/-! Theorem-free definitions copied literally into the independent Palomar files. -/
namespace Pauplin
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
end Pauplin
