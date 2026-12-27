import ConsistentScan.Distribution
import ConsistentScan.Marginal

namespace ConsistentScan

open scoped Classical

open scoped BigOperators

noncomputable section

variable {V E C A : Type*} [Fintype V] [Fintype E] [Fintype C] [Fintype A]

abbrev ColumnSite (col : V → C) (c : C) := {v : V // col v = c}
abbrev ColumnEdge (col : V → C) (left : E → V) (c : C) :=
  {e : E // col (left e) = c}

def graphScore (left right : E → V) (σ : A → A → ℕ) (x : V → A) : ℕ :=
  ∑ e, σ (x (left e)) (x (right e))

def localColumnScore (col : V → C) (left right : E → V)
    (hc : ∀ e, col (left e) = col (right e)) (σ : A → A → ℕ)
    (c : C) (x : ColumnSite col c → A) : ℕ :=
  ∑ e : ColumnEdge col left c,
    σ (x ⟨left e.val, e.property⟩)
      (x ⟨right e.val, (hc e.val).symm.trans e.property⟩)

def splitLabels (col : V → C) :
    (V → A) ≃ ((c : C) → ColumnSite col c → A) :=
  (Equiv.arrowCongr (Equiv.sigmaFiberEquiv col).symm (Equiv.refl A)).trans
    (Equiv.piCurry (fun (c : C) (_ : ColumnSite col c) => A))

@[simp] theorem splitLabels_apply (col : V → C) (x : V → A)
    (c : C) (v : ColumnSite col c) : splitLabels col x c v = x v.val := rfl

/-- The consistency witness partitions actual residue comparisons into columns.
This is derived from the edge endpoints, rather than assumed score independence. -/
theorem graphScore_columns (col : V → C) (left right : E → V)
    (hc : ∀ e, col (left e) = col (right e)) (σ : A → A → ℕ)
    (x : V → A) :
    (∑ c, localColumnScore col left right hc σ c (splitLabels col x c)) =
      graphScore left right σ x := by
  classical
  unfold localColumnScore graphScore
  simp only [splitLabels_apply]
  let equiv := Equiv.sigmaFiberEquiv (fun e => col (left e))
  let f := fun e => σ (x (left e)) (x (right e))
  exact (Fintype.sum_sigma (f ∘ equiv)).symm.trans (equiv.sum_comp f)

theorem column_mass_partition (col : V → C) (p : V → A → ℚ) (x : V → A) :
    (∏ c, ∏ v : ColumnSite col c, p v.val (splitLabels col x c v)) =
      ∏ v, p v (x v) := by
  classical
  simp only [splitLabels_apply]
  let equiv := Equiv.sigmaFiberEquiv col
  let f := fun v => p v (x v)
  exact (Fintype.prod_sigma (f ∘ equiv)).symm.trans (equiv.prod_comp f)

/-- Literal comparison-graph PGF factorization. Each shared residue is sampled
once; cycles, nonuniform backgrounds and asymmetric scores are all retained. -/
theorem graphPGF_columns (col : V → C) (left right : E → V)
    (hc : ∀ e, col (left e) = col (right e))
    (p : V → A → ℚ) (σ : A → A → ℕ) :
    scorePGF (fun x : V → A => ∏ v, p v (x v)) (graphScore left right σ) =
      ∏ c, scorePGF (fun x : ColumnSite col c → A => ∏ v, p v.val (x v))
        (localColumnScore col left right hc σ c) := by
  classical
  rw [column_factorization]
  unfold scorePGF
  refine Fintype.sum_equiv (splitLabels col) _ _ ?_
  intro x
  change Polynomial.monomial (graphScore left right σ x) (∏ v, p v (x v)) =
    Polynomial.monomial (∑ c, localColumnScore col left right hc σ c (splitLabels col x c))
      (∏ c, ∏ v : ColumnSite col c, p v.val (splitLabels col x c v))
  rw [graphScore_columns, column_mass_partition]

end

end ConsistentScan
