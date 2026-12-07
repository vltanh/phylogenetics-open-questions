module

public import ColorQuotas.Results

public section

namespace ColorQuotasChallenge

open ColorQuotas

/-- The cyclic reconstruction rounds every interval of columns up or down in each row. -/
theorem rounded_intervals {d m : ℕ} (v : Fin d → ℕ)
    (s : Fin m) (a b : ℕ) (hab : a ≤ b) (hbd : b ≤ d) :
    let n := interval v (Equiv.refl _) a b
    interval (row v m s) (Equiv.refl _) a b ∈ ({n/m, (n+m-1)/m} : Finset ℕ) := by
  exact ColorQuotas.rounded_intervals v s a b hab hbd

/-- Cyclic reconstruction distributes the exact total of each column. -/
theorem row_totals {d m : ℕ} (hm : 0 < m) (v : Fin d → ℕ) (i : Fin d) :
    ∑ s : Fin m, row v m s i = v i := by
  exact ColorQuotas.row_totals hm v i

/-- The cyclic row vector changes only at residues of nonempty prefixes. -/
theorem few_rows {d m : ℕ} (hm : 0 < m) (v : Fin d → ℕ) :
    (rowKinds (m := m) v).card ≤ d + 1 := by
  exact ColorQuotas.few_rows hm v

end ColorQuotasChallenge
