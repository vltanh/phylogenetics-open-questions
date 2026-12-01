module
public import OrderBudget.Results
public section

namespace OrderBudgetChallenge
open OrderBudget

theorem obstruction (M : Table) (R C : Finset ℕ) :
    Ordered M R C ↔ ¬ ∃ e, conflict M R C e :=
  OrderBudget.obstruction M R C

theorem anchor_search (M : Table) (n m a b : ℕ) (ha : a < n) (hb : b < m) :
    Quota M (Finset.range n) (Finset.range m) (n-a) (m-b) ↔
    ∃ r < a+1, search M r (a+b) (Finset.range n) (anchorOrder M r m) a b :=
  OrderBudget.anchor_search M n m a b ha hb

theorem matrix_kernel (M : Table) (R C : Finset ℕ) (a b : ℕ)
    (ha : a < R.card) (hb : b < C.card) :
    ∃ R' ⊆ R, ∃ C' ⊆ C,
      a < R'.card ∧ b < C'.card ∧ R'.card+C'.card ≤ 4*(a+b+1)^4+a+b+2 ∧
      (∀ A ⊆ R', ∀ B ⊆ C', A.card ≤ a → B.card ≤ b →
        (Ordered M (R' \ A) (C' \ B) ↔ Ordered M (R \ A) (C \ B))) ∧
      (Quota M R' C' (R'.card-a) (C'.card-b) ↔ Quota M R C (R.card-a) (C.card-b)) :=
  OrderBudget.matrix_kernel M R C a b ha hb

theorem row_optimum (G : Graph) (k c : ℕ) (hk : 2 ≤ k) (hv : k ≤ G.n)
    (he : k.choose 2 ≤ G.edges.length) :
    Quota (rowMatrix G k) (Finset.range (G.n+k+1)) (Finset.range (2*G.edges.length))
      (G.n+1) c ↔ c ≤ G.edges.length + densest G k :=
  OrderBudget.row_optimum G k c hk hv he

theorem column_optimum (G : Graph) (k r : ℕ) (hk : 2 ≤ k) (hv : k ≤ G.n)
    (he : k.choose 2 ≤ G.edges.length) :
    Quota (colMatrix G) (Finset.range (2*G.edges.length+1)) (Finset.range (2*G.n))
      r (2*G.n-k) ↔ r ≤ G.edges.length + 1 + densest G k :=
  OrderBudget.column_optimum G k r hk hv he

end OrderBudgetChallenge
