module
public import ColorQuotas.Defs
@[expose] public noncomputable section
namespace ColorQuotas

/-- Lemma 1. The cyclic reconstruction consumes the exact totals for every type. -/
theorem row_totals {d m : ℕ} (hm : 0 < m) (v : Fin d → ℕ) (i : Fin d) :
    ∑ s : Fin m, row v m s i = v i := by
  sorry

/-- Lemma 1. Every row simultaneously rounds every interval up or down. -/
theorem rounded_intervals {d m : ℕ} (hm : 0 < m) (v : Fin d → ℕ)
    (s : Fin m) (a b : ℕ) (hab : a ≤ b) (hbd : b ≤ d) :
    let n := interval v (Equiv.refl _) a b
    interval (row v m s) (Equiv.refl _) a b ∈ ({n/m, (n+m-1)/m} : Finset ℕ) := by
  sorry

/-- Lemma 1. The row vector changes at most d times along the residues. -/
theorem few_rows {d m : ℕ} (hm : 0 < m) (v : Fin d → ℕ) :
    (rowKinds (m := m) v).card ≤ d+1 := by
  sorry

/-- Theorem 2. The bounded-variable aggregate system exactly decides graph coloring. -/
theorem feasible_iff {d t : ℕ} (G : Instance d t)
    (hsize : ∀ i, 0 < G.supply i)
    (hloop : ∀ i, (i,i) ∉ G.edges)
    (hq : ∀ j, ∀ q ∈ (G.profile j).quotas, q.start < q.stop ∧ q.stop ≤ d ∧ q.lower ≤ q.upper) :
    graphColorable G ↔ aggregate G := by
  sorry

/-- Theorem 3. The two-type binary-size slice realizes positive Subset Sum. -/
theorem bipartite_subset_sum {t : ℕ} (w : Fin t → ℕ) (a b : ℕ)
    (hw : ∀ j, 0 < w j) (ha : 0 < a) (hb : 0 < b) (ht : ∑ j, w j = a+b) :
    graphColorable (twoSides w a b) ↔ ∃ S : Finset (Fin t), ∑ j ∈ S, w j = a := by
  sorry

end ColorQuotas
