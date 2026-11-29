module

public import MetricProjection.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace MetricProjection

open scoped BigOperators

variable {I J α : Type}

@[simp] theorem row_project (f : J → I) (A : Alignment I α) (j : J) :
    row (project f A) j = row A (f j) := by
  simp [row, project, List.filterMap_map, Function.comp_def]

theorem project_aligns (f : J → I) {S : I → List α} {A : Alignment I α}
    (h : Aligns S A) : Aligns (fun j => S (f j)) (project f A) := by
  intro j
  simpa using h (f j)

@[simp] theorem pairCost_project (δ : Option α → Option α → ℚ)
    (f : J → I) (A : Alignment I α) (i j : J) :
    pairCost δ (project f A) i j = pairCost δ A (f i) (f j) := by
  simp [pairCost, project, List.map_map, Function.comp_def]

@[simp] theorem pairCost_cons (δ : Option α → Option α → ℚ)
    (c : I → Option α) (A : Alignment I α) (i j : I) :
    pairCost δ (c :: A) i j = δ (c i) (c j) + pairCost δ A i j := by
  simp [pairCost]

theorem unitScore_metric [DecidableEq α] : MetricScore (@unitScore α _) := by
  constructor
  · intro a b; simp only [unitScore]; split_ifs <;> norm_num
  · intro a; simp [unitScore]
  · intro a b; simp only [unitScore]; split_ifs <;> simp_all
  · intro a b c
    simp only [unitScore]
    split_ifs <;> simp_all <;> norm_num

/-- Every actual alignment, of any number or lengths of sequences, has a metric
pair-cost vector when the score on letters and gaps is metric. -/
theorem pairCost_metric {δ : Option α → Option α → ℚ} (hδ : MetricScore δ)
    (A : Alignment I α) : PairMetric (pairCost δ A) := by
  induction A with
  | nil =>
    constructor <;> intros <;> simp [pairCost]
  | cons c A ih =>
    constructor
    · intro i j
      simp only [pairCost_cons]
      exact add_nonneg (hδ.nonneg _ _) (ih.nonneg _ _)
    · intro i
      simp [pairCost_cons, hδ.self, ih.self]
    · intro i j
      simp only [pairCost_cons, hδ.symm (c i) (c j), ih.symm i j]
    · intro i j k
      simp only [pairCost_cons]
      have h1 := hδ.triangle (c i) (c j) (c k)
      have h2 := ih.triangle i j k
      linarith

variable {R E V K : Type} [Fintype R] [Fintype E]

/-- Weak duality for checked rational certificates; no optimizer is trusted. -/
theorem certificate_bound {a : R → E → ℚ} {w : E → ℚ} {weights : R → ℚ}
    (h : Certificate a w weights) {b : R → ℚ} {x : E → ℚ}
    (hx : ∀ e, 0 ≤ x e) (hb : ∀ r, b r ≤ ∑ e, a r e * x e) :
    ∑ r, weights r * b r ≤ ∑ e, w e * x e := by
  calc
    ∑ r, weights r * b r ≤ ∑ r, weights r * (∑ e, a r e * x e) :=
      Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left (hb r) (h.nonneg r))
    _ = ∑ e, (∑ r, weights r * a r e) * x e := by
      simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    _ ≤ ∑ e, w e * x e :=
      Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_right (h.capacity e) (hx e))

/-- Fixed certificates preserve one-step consistency, including zero-valued rows
for column-valid constraints such as triangle and hypermetric inequalities. -/
theorem certificate_consistent {a : R → E → ℚ} {w : E → ℚ} {weights : R → ℚ}
    (h : Certificate a w weights) {h₀ h₁ : R → ℚ} {c : E → ℚ}
    (hc : ∀ e, 0 ≤ c e)
    (step : ∀ r, h₀ r ≤ (∑ e, a r e * c e) + h₁ r) :
    ∑ r, weights r * h₀ r ≤ (∑ e, w e * c e) + ∑ r, weights r * h₁ r := by
  have hb : ∀ r, h₀ r - h₁ r ≤ ∑ e, a r e * c e := by
    intro r
    linarith [step r]
  have H := certificate_bound h hc hb
  simp_rw [mul_sub, Finset.sum_sub_distrib] at H
  linarith

/-- Any finite pointwise maximum of consistent certificate potentials is
consistent. The maximizer may change from state to state. -/
theorem maximum_consistent [DecidableEq K] (C : Finset K) (hne : C.Nonempty)
    (H₀ H₁ : K → ℚ) (cost : ℚ)
    (h : ∀ k ∈ C, H₀ k ≤ cost + H₁ k) :
    C.sup' hne H₀ ≤ cost + C.sup' hne H₁ := by
  apply Finset.sup'_le
  intro k hk
  have hmax : H₁ k ≤ C.sup' hne H₁ := Finset.le_sup' H₁ hk
  linarith [h k hk]

end MetricProjection
