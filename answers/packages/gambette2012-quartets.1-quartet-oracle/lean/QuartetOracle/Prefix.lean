module

public import QuartetOracle.Crossings

@[expose] public section

namespace QuartetOracle

theorem link_flip (A : Segment) (x y : Bool) :
    A.link x y ↔ A.link (!x) (!y) := by
  unfold Segment.link
  rw [Bool.not_not, Bool.not_not]
  exact quartet_swap_pairs _ _ _ _ _

theorem link_count (A : Segment) :
    A.link = (counts A).allowed := by
  have f := link_flip A false false
  have t := link_flip A false true
  simp only [Bool.not_false, Bool.not_true] at f t
  funext x y
  apply propext
  by_cases a : A.link false false <;> by_cases b : A.link false true <;>
    cases x <;> cases y <;> simp [counts, Counts.allowed, ← f, ← t, a, b]

theorem count_product (A B : Counts) :
    product A.allowed B.allowed = (A.plus B).allowed := by
  funext x y
  apply propext
  cases x <;> cases y <;>
    simp only [product, Bool.exists_bool, Counts.allowed, Counts.plus, Bool.false_eq_true,
      Bool.true_eq_false, false_iff, eq_self, true_iff] <;> omega

theorem count_comm (A B : Counts) :
    product A.allowed B.allowed = product B.allowed A.allowed := by
  rw [count_product, count_product]
  simp only [Counts.plus, Nat.add_comm]

theorem totals_append (P L : List Segment) :
    totals (P ++ L) = (totals P).plus (totals L) := by
  induction P with
  | nil =>
    simp [totals, Counts.plus]
  | cons B P ih =>
    simp [totals, ih, Counts.plus, Nat.add_assoc]

theorem totals_diff (P L : List Segment) :
    (totals (P ++ L)).diff (totals P) = totals L := by
  rw [totals_append]
  simp [Counts.diff, Counts.plus]

theorem totals_reverse (L : List Segment) :
    totals L.reverse = totals L := by
  induction L with
  | nil => rfl
  | cons B L ih =>
    rw [List.reverse_cons, totals_append, ih]
    simp [totals, Counts.plus, Nat.add_comm]

theorem prefix_link (A : Segment) (L P : List Segment) :
    (L.foldl Segment.join A).link =
      ((totals (P ++ A :: L)).diff (totals P)).allowed := by
  rw [path_product, totals_diff]
  suffices ∀ b : Counts, (L.map Segment.link).foldl product b.allowed =
      (b.plus (totals L)).allowed by
    rw [link_count A, this]
    rfl
  induction L with
  | nil =>
    intro b
    simp [totals, Counts.plus]
  | cons B L ih =>
    intro b
    rw [List.map_cons, List.foldl_cons, link_count B, count_product, ih]
    simp only [totals, Counts.plus, Nat.add_assoc]

end QuartetOracle
