module
public import QuartetApprox.Bounds
public section
namespace QuartetApprox

/-- The DFS leaves attached on an edge are an outer interval minus its nested
inner interval. Their two anchor-free runs bound the group cardinality. -/
theorem edge_interval (l p q r w : ℕ) (lp : l≤p) (pq : p≤q) (qr : q≤r)
    (left : p-l ≤ 2*w) (right : r-q ≤ 2*w) :
    ((Finset.Ico l r) \ (Finset.Ico p q)).card ≤ 4*w := by
  have h : (Finset.Ico l r) \ (Finset.Ico p q) = Finset.Ico l p ∪ Finset.Ico q r := by
    ext i
    simp only [Finset.mem_sdiff,Finset.mem_Ico,Finset.mem_union]
    omega
  rw [h]
  calc
    _ ≤ (Finset.Ico l p).card+(Finset.Ico q r).card := Finset.card_union_le _ _
    _ ≤ _ := by simp; omega

/-- Each erroneous input triple can be charged at each split containing all
three leaves. This is weighted and permits multiple requests on the same triple. -/
theorem chain_charge {A B} [DecidableEq A] [DecidableEq B]
    (nodes : Finset A) (errors : Finset B) (weight : B → ℕ) (cost : A → ℕ)
    (visits : B → Finset A) (d : ℕ)
    (per : ∀ v∈nodes, cost v ≤ ∑ t∈errors, if v∈visits t then weight t else 0)
    (depth : ∀ t∈errors,(visits t).card≤d) :
    ∑ v∈nodes,cost v ≤ d * ∑ t∈errors,weight t := by
  calc
    _ ≤ ∑ v∈nodes,∑ t∈errors,if v∈visits t then weight t else 0 := Finset.sum_le_sum per
    _ = ∑ t∈errors,∑ v∈nodes,if v∈visits t then weight t else 0 := Finset.sum_comm
    _ ≤ ∑ t∈errors,d*weight t := by
      apply Finset.sum_le_sum
      intro t ht
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const,smul_eq_mul]
      apply Nat.mul_le_mul_right
      exact (Finset.card_le_card (show (nodes.filter fun v => v∈visits t) ⊆ visits t from
        fun _ h => (Finset.mem_filter.mp h).2)).trans (depth t ht)
    _ = _ := (Finset.mul_sum _ _ _).symm

end QuartetApprox
