module
public import ColorQuotas.Results
@[expose] public noncomputable section

namespace ColorQuotasChallenge
open ColorQuotas

theorem row_totals {d m : ℕ} (hm : 0 < m) (v : Fin d → ℕ) (i : Fin d) :
    ∑ s : Fin m, row v m s i = v i := by
  exact ColorQuotas.row_totals hm v i

theorem rounded_intervals {d m : ℕ} (hm : 0 < m) (v : Fin d → ℕ)
    (s : Fin m) (a b : ℕ) (hab : a ≤ b) (hbd : b ≤ d) :
    let n := interval v (Equiv.refl _) a b
    interval (row v m s) (Equiv.refl _) a b ∈ ({n/m, (n+m-1)/m} : Finset ℕ) := by
  exact ColorQuotas.rounded_intervals hm v s a b hab hbd

theorem few_rows {d m : ℕ} (hm : 0 < m) (v : Fin d → ℕ) :
    (rowKinds (m := m) v).card ≤ d+1 := by
  exact ColorQuotas.few_rows hm v

theorem feasible_iff {d t : ℕ} (G : Instance d t)
    (hsize : ∀ i, 0 < G.supply i)
    (hloop : ∀ i, (i,i) ∉ G.edges)
    (hq : ∀ j, ∀ q ∈ (G.profile j).quotas, q.start < q.stop ∧ q.stop ≤ d ∧ q.lower ≤ q.upper) :
    graphColorable G ↔ aggregate G := by
  exact ColorQuotas.feasible_iff G hsize hloop hq

theorem bipartite_subset_sum {t : ℕ} (w : Fin t → ℕ) (a b : ℕ)
    (hw : ∀ j, 0 < w j) (ha : 0 < a) (hb : 0 < b) (ht : ∑ j, w j = a+b) :
    graphColorable (twoSides w a b) ↔ ∃ S : Finset (Fin t), ∑ j ∈ S, w j = a := by
  exact ColorQuotas.bipartite_subset_sum w a b hw ha hb ht

end ColorQuotasChallenge
