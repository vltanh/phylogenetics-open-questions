import ParametricKimura.Defs

open scoped BigOperators

namespace ParametricKimuraChallenge
open ParametricKimura
noncomputable section

theorem uniquely_exposed_tuple {I : Type*} [Fintype I] {d : ℕ}
    (s : I → Set (Summary d)) (v : Summary d)
    (h : exposed (sumSet s) v) :
    ∃! u : I → Summary d, (∀ i, u i ∈ s i) ∧ tupleSum u = v := by
  sorry

theorem shared_lex_exposes {I : Type*} [Fintype I] {d : ℕ}
    (s : I → Set (Summary d)) (c : Summary d) (u : I → Summary d)
    (hfinite : ∀ i, (s i).Finite) (h : ∀ i, selects (s i) c (u i)) :
    exposed (sumSet s) (tupleSum u) ∧ selects (sumSet s) c (tupleSum u) := by
  sorry

theorem restricted_vertex_test {d : ℕ} (s cset : Set (Summary d))
    (v : Summary d) (hf : s.Finite) (hv : exposed s v) :
    (∃ c ∈ cset, selects s c v) ↔
    (∃ c ∈ cset, ∀ u, exposed s u →
        value c u ≤ value c v ∧ (lexBefore u v → value c u < value c v)) := by
  sorry

theorem score_line_constant {d : ℕ} (s : Set (Summary d)) (c u : Summary d)
    (a b t₁ t₂ : ℝ) (x : Summary d)
    (ht₁ : t₁ ∈ Set.Ioo a b) (ht₂ : t₂ ∈ Set.Ioo a b)
    (hcuts : ∀ y ∈ s, ∀ z ∈ s, value u y ≠ value u z →
      ∀ t ∈ Set.Ioo a b, value (fun j => c j + t * u j) y ≠
                              value (fun j => c j + t * u j) z)
    (hx : selects s (fun j => c j + t₁ * u j) x) :
    selects s (fun j => c j + t₂ * u j) x := by
  sorry

theorem kimura_log_products (p q r : ℝ) (h₁ : 0 < 1-2*q-p-r)
    (h₂ : 0 < 1-2*(p+r)) (h₃ : 0 < 1-2*(p+q)) (h₄ : 0 < 1-2*(q+r)) :
    corrected80 p q r = -Real.log ((1-2*q-p-r)^2*(1-2*(p+r))) / 4 ∧
      corrected81 p q r = -Real.log ((1-2*(p+q))*(1-2*(p+r))*(1-2*(q+r))) / 4 := by
  sorry

theorem product_comparison {I : Type*} [Fintype I] (r : I → ℝ) (a : I → ℤ)
    (hr : ∀ i, 0 < r i) :
    (0 < ∑ i, (a i : ℝ) * Real.log (r i)) ↔ 1 < ∏ i, (r i)^(a i) := by
  sorry

theorem log_series_interval (x : ℝ) (n : ℕ) (hx : 1 ≤ x) :
    truncatedLog x n ≤ Real.log x ∧ Real.log x ≤ truncatedLog x n + tailBound x n := by
  sorry

theorem multiplicative_reduction (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Real.log (a*b/c) = Real.log a + Real.log b - Real.log c := by
  sorry

end
end ParametricKimuraChallenge
