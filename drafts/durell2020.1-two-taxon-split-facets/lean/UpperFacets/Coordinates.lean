module

public import UpperFacets.Main

@[expose] public section
noncomputable section
namespace UpperFacets
open scoped BigOperators

/-- Usual dot product of symmetric off-diagonal coordinate arrays. -/
def objective {α : Type} [Fintype α] (A y : Coeff α) : ℝ :=
  (∑ i, ∑ j, A i j * y i j) / 2

def basePoint (r : Fin 9) : Coeff (Fin 5) := fun i j =>
  ∑ e : Fin 10, baseRows r e / 2 * special (edgePairs e).1 (edgePairs e).2 i j

/-- Explicit coordinates, in addition to the dual representation `eval`. -/
def point : {n : ℕ} → Witness n → Coeff (Labels n)
  | 0, .base r => basePoint r
  | _ + 1, .grow p _ w => expand p (point w)

theorem expand_symmetric {α : Type} [DecidableEq α] (p : α) (y : Coeff α)
    (hs : Symmetric y) : Symmetric (expand p y) := by
  intro i j
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j => simp [expand, hs j p]
  | some i =>
    cases j with
    | none => simp [expand, hs i p]
    | some j => simp [expand, or_comm, hs j i]

theorem expand_diag {α : Type} [DecidableEq α] (p : α) (y : Coeff α)
    (hd : ∀ i, y i i = 0) : ∀ i, expand p y i i = 0 := by
  intro i
  cases i <;> simp [expand, hd]

theorem expand_preserves_distinguished {α : Type} [DecidableEq α]
    (a b p : α) (hp : p ≠ a ∧ p ≠ b) (y : Coeff α) :
    expand p y (some a) (some b) = y a b := by
  simp [expand, Ne.symm hp.1, Ne.symm hp.2]

theorem point_symmetric {n : ℕ} (w : Witness n) : Symmetric (point w) := by
  induction w with
  | base r =>
    intro i j
    simp only [point, basePoint]
    apply Finset.sum_congr rfl
    intro e _
    congr 1
    simp [special, and_comm, or_comm]
  | grow p hp w ih => exact expand_symmetric p (point w) ih

theorem point_diag {n : ℕ} (w : Witness n) : ∀ i, point w i i = 0 := by
  induction w with
  | base r =>
    intro i
    fin_cases r <;> fin_cases i <;>
      norm_num [point, basePoint, baseRows, edgePairs, special, Fin.sum_univ_succ]
  | grow p hp w ih => exact expand_diag p (point w) ih

/-- Actual coordinate arithmetic behind the dual recurrence. -/
theorem objective_expand {α : Type} [Fintype α] [DecidableEq α]
    (p : α) (A : Coeff (Option α)) (y : Coeff α)
    (hA : Symmetric A) (hy : Symmetric y) (hd : ∀ i, y i i = 0) :
    objective A (expand p y) = A none (some p) + objective (pull p A) y := by
  let O := ∑ i, ∑ j, A (some i) (some j) * expand p y (some i) (some j)
  let S := ∑ j, A none (some j) * y p j
  let C := ∑ j, A none (some j) * expand p y none (some j)
  have hpair (i j : α) :
      pull p A i j * y i j = A (some i) (some j) * expand p y (some i) (some j) +
        (if i = p then A none (some j) * y p j / 2 else 0) +
        (if j = p then A none (some i) * y i p / 2 else 0) := by
    by_cases hip : i = p <;> by_cases hjp : j = p
    · subst i; subst j; simp [pull, expand, hd]
    · subst i; simp [pull, expand, hjp]; ring
    · subst j; simp [pull, expand, hip]; ring
    · simp [pull, expand, hip, hjp]
  have hP : (∑ i, ∑ j, pull p A i j * y i j) = O + S := by
    have hy' (i : α) : y i p = y p i := hy i p
    simp_rw [hpair, Finset.sum_add_distrib, hy']
    simp only [Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, Finset.sum_const_zero, if_true]
    simp_rw [← Finset.sum_div]
    change O + S / 2 + S / 2 = O + S
    ring
  have hcross (j : α) : A none (some j) * expand p y none (some j) =
      A none (some j) * y p j / 2 + if j = p then A none (some p) else 0 := by
    by_cases hjp : j = p
    · subst j; simp [expand, hd]
    · simp [expand, hjp]
      ring
  have hC : C = A none (some p) + S / 2 := by
    dsimp [C, S]
    simp_rw [hcross]
    rw [Finset.sum_add_distrib, Finset.sum_div]
    simp
    ring
  have hreverse : (∑ i, A (some i) none * expand p y (some i) none) = C := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hA (some i) none, expand_symmetric p y hy (some i) none]
  have hfull : objective A (expand p y) = (O + 2 * C) / 2 := by
    unfold objective
    rw [Fintype.sum_option]
    simp_rw [Fintype.sum_option]
    rw [show expand p y none none = 0 from rfl, mul_zero, zero_add,
      Finset.sum_add_distrib, hreverse]
    dsimp [O, C]
    ring
  rw [hfull, hC]
  unfold objective
  rw [hP]
  ring

theorem base_objective (r : Fin 9) (A : Coeff (Fin 5)) (hs : Symmetric A) :
    objective A (basePoint r) = baseEval r A := by
  have s10 := hs 1 0
  have s20 := hs 2 0
  have s30 := hs 3 0
  have s40 := hs 4 0
  have s21 := hs 2 1
  have s31 := hs 3 1
  have s41 := hs 4 1
  have s32 := hs 3 2
  have s42 := hs 4 2
  have s43 := hs 4 3
  fin_cases r <;> norm_num [objective, basePoint, baseEval, baseRows,
    edgePairs, special, Fin.sum_univ_succ] <;> linarith

/-- `eval` is exactly the dot product with the explicitly defined weighted point. -/
theorem objective_eq_eval {n : ℕ} (w : Witness n) (A : Coeff (Labels n))
    (hs : Symmetric A) : objective A (point w) = eval w A := by
  induction w with
  | base r => exact base_objective r A hs
  | @grow n p hp w ih =>
    rw [point, objective_expand p A (point w) hs (point_symmetric w) (point_diag w),
      ih (pull p A) (pull_symmetric p A hs)]
    rfl

/-- Coordinate version of the uniform complete affine-normal certificate. -/
theorem point_affine_normal_certificate (n : ℕ) (A : Coeff (Labels n))
    (hs : Symmetric A) :
    (∃ c : ℝ, ∀ w : Witness n, objective A (point w) = c) ↔ NormalForm n A := by
  simp_rw [objective_eq_eval _ _ hs]
  exact affine_normal_certificate n A hs

end UpperFacets
