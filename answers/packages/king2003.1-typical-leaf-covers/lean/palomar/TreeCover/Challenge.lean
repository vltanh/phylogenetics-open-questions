import Mathlib

/-! Algebraic core of the sharp cherry-scale leaf-cover formula and
the farthest-uncovered/nearest-center merge lemma. The graph/tree
representation and probabilistic laws are proved in the paper. -/
namespace TreeCover

def budget (m c : ℕ) : ℕ :=
  max ((m + 1) / 2) (m - c)

theorem budget_lower (m c b t : ℕ)
    (hcovered : m ≤ b + t)
    (hcenters : t ≤ b)
    (hcherries : t ≤ c) :
    budget m c ≤ b := by
  sorry

theorem budget_feasible (n c m : ℕ)
    (hcherries : 2 * c ≤ n)
    (htarget : m ≤ n) :
    ∃ t v : ℕ,
      t ≤ c ∧ v ≤ n - 2 * c ∧
      t + v = budget m c ∧
      m ≤ 2 * t + v := by
  sorry

theorem budget_sharp (n c m : ℕ)
    (hcherries : 2 * c ≤ n)
    (htarget : m ≤ n) :
    (∀ b t : ℕ, m ≤ b + t → t ≤ b →
      t ≤ c → budget m c ≤ b) ∧
    (∃ t v : ℕ, t ≤ c ∧ v ≤ n - 2 * c ∧
      t + v = budget m c ∧ m ≤ 2 * t + v) := by
  sorry

theorem cross_remains_iff {A B : Type*}
    (U : Finset A) (S : Finset B)
    (distU : A → ℝ) (distS : B → ℝ)
    (f s τ : ℝ)
    (hf : ∀ i ∈ U, distU i ≤ f)
    (hf_attain : ∃ i ∈ U, distU i = f)
    (hs : ∀ j ∈ S, s ≤ distS j)
    (hs_attain : ∃ j ∈ S, distS j = s) :
    (∃ i ∈ U, ∀ j ∈ S, τ < distU i + distS j) ↔
      τ < f + s := by
  sorry

theorem cross_farthest_witness {A B : Type*}
    (U : Finset A) (S : Finset B)
    (distU : A → ℝ) (distS : B → ℝ)
    (f s τ : ℝ)
    (hf_attain : ∃ i ∈ U, distU i = f)
    (hs : ∀ j ∈ S, s ≤ distS j)
    (hcross : τ < f + s) :
    ∃ i ∈ U, distU i = f ∧
      ∀ j ∈ S, τ < distU i + distS j := by
  sorry

end TreeCover
