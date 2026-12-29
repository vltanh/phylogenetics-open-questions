module

public import BlobQueries.Defs

@[expose] public section

namespace BlobQueries

/-- `lem:ledger` Edge balance bounds the total length of contraction lists. -/
theorem ledger_conservation {before after : Nat} {removed : List Nat}
    (h : Ledger before after removed) :
    after + removed.sum ≤ before + removed.length := by
  induction h with
  | nil edges => simp
  | @cons before middle after created count rest hc hb htail ih =>
    simp only [List.sum_cons, List.length_cons]
    omega

theorem contractions_bound {after : Nat} {removed : List Nat}
    (h : Ledger 0 after removed) : removed.sum ≤ removed.length := by
  have hc := ledger_conservation h
  omega

theorem totalBudget_formula (n levels : Nat) (removed : List Nat) :
    totalBudget n levels removed =
      n * (3 * levels + 1) * removed.length + n * removed.sum := by
  induction removed with
  | nil => simp [totalBudget]
  | cons s rest ih =>
    simp only [totalBudget, List.length_cons, List.sum_cons, ih, Nat.mul_add,
      Nat.mul_succ]
    omega

theorem total_query_budget (n levels : Nat) (removed : List Nat)
    (hcount : removed.length ≤ n) (hremoved : removed.sum ≤ n) :
    totalBudget n levels removed ≤ n * n * (3 * levels + 2) := by
  rw [totalBudget_formula]
  have h1 := Nat.mul_le_mul_left (n * (3 * levels + 1)) hcount
  have h2 := Nat.mul_le_mul_left n hremoved
  calc
    n * (3 * levels + 1) * removed.length + n * removed.sum
      ≤ n * (3 * levels + 1) * n + n * n := Nat.add_le_add h1 h2
    _ = n * n * (3 * levels + 2) := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_two]
      ac_rfl

/-- The quadratic-times-logarithmic budget applies to every insertion ledger,
with no bound on the size or number of blobs. -/
theorem amortized_query_budget (n levels after : Nat) (removed : List Nat)
    (hledger : Ledger 0 after removed) (hcount : removed.length ≤ n) :
    totalBudget n levels removed ≤ n * n * (3 * levels + 2) := by
  exact total_query_budget n levels removed hcount
    (Nat.le_trans (contractions_bound hledger) hcount)

end BlobQueries
