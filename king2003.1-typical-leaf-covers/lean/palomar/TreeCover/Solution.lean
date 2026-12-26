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
  unfold budget
  apply max_le
  · omega
  · omega

theorem budget_feasible (n c m : ℕ)
    (hcherries : 2 * c ≤ n)
    (htarget : m ≤ n) :
    ∃ t v : ℕ,
      t ≤ c ∧ v ≤ n - 2 * c ∧
      t + v = budget m c ∧
      m ≤ 2 * t + v := by
  by_cases h : m ≤ 2 * c
  · refine ⟨(m + 1) / 2, 0, ?_, ?_, ?_, ?_⟩
    · omega
    · omega
    · unfold budget
      omega
    · omega
  · refine ⟨c, m - 2 * c, ?_, ?_, ?_, ?_⟩
    · omega
    · omega
    · unfold budget
      omega
    · omega

theorem budget_sharp (n c m : ℕ)
    (hcherries : 2 * c ≤ n)
    (htarget : m ≤ n) :
    (∀ b t : ℕ, m ≤ b + t → t ≤ b →
      t ≤ c → budget m c ≤ b) ∧
    (∃ t v : ℕ, t ≤ c ∧ v ≤ n - 2 * c ∧
      t + v = budget m c ∧ m ≤ 2 * t + v) := by
  constructor
  · intro b t hm hb hc
    exact budget_lower m c b t hm hb hc
  · exact budget_feasible n c m hcherries htarget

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
  constructor
  · rintro ⟨i, hi, hall⟩
    obtain ⟨j, hj, hjs⟩ := hs_attain
    have hbound := hf i hi
    have hcross := hall j hj
    rw [hjs] at hcross
    linarith
  · intro h
    obtain ⟨i, hi, hif⟩ := hf_attain
    refine ⟨i, hi, ?_⟩
    intro j hj
    have hbound := hs j hj
    rw [hif]
    linarith

theorem cross_farthest_witness {A B : Type*}
    (U : Finset A) (S : Finset B)
    (distU : A → ℝ) (distS : B → ℝ)
    (f s τ : ℝ)
    (hf_attain : ∃ i ∈ U, distU i = f)
    (hs : ∀ j ∈ S, s ≤ distS j)
    (hcross : τ < f + s) :
    ∃ i ∈ U, distU i = f ∧
      ∀ j ∈ S, τ < distU i + distS j := by
  obtain ⟨i, hi, hif⟩ := hf_attain
  refine ⟨i, hi, hif, ?_⟩
  intro j hj
  have hbound := hs j hj
  rw [hif]
  linarith

end TreeCover
