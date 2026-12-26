module

public import LongEdgeParsimony.Walk

@[expose] public section

namespace LongEdgeParsimonyProof

open LongEdgeParsimony Finset

def chain {M : ℕ} : List (Signed M) → Finset (Adjacency M)
  | [] => ∅
  | [_] => ∅
  | a :: b :: l => insert (Joint a b) (chain (b :: l))

def link {M : ℕ} (x y : List (Signed M)) : Finset (Adjacency M) :=
  if h : x ≠ [] ∧ y ≠ [] then {Joint (x.getLast h.1) (y.head h.2)} else ∅

def circle {M : ℕ} (x : List (Signed M)) : Finset (Adjacency M) :=
  chain x ∪ link x x

private theorem zip_chain {M : ℕ} (a t : Signed M) (w : List (Signed M)) :
    (((a::w).zip (w ++ [t])).map fun p => Joint p.1 p.2).toFinset =
      chain (a :: w) ∪ link (a :: w) [t] := by
  induction w generalizing a with
  | nil => simp [chain, link]
  | cons b w ih =>
    simp only [List.cons_append, List.zip_cons_cons, List.map_cons, List.toFinset_cons, ih]
    simp [chain, link, List.getLast_cons (show b :: w ≠ [] by simp)]

theorem adj_circle {M : ℕ} (g : Genome M) : Adj g = circle g.val := by
  unfold Adj
  cases g.val with
  | nil => simp [circle, chain, link]
  | cons a w =>
    rw [List.tail_cons, show (a::w).take 1 = [a] by rfl, zip_chain]
    simp [circle, link]

theorem chain_append {M : ℕ} (x y : List (Signed M)) :
    chain (x ++ y) = chain x ∪ chain y ∪ link x y := by
  induction x with
  | nil => simp [link, chain]
  | cons a x ih =>
    cases x with
    | nil =>
      cases y <;> simp [chain, link]
    | cons b x =>
      simp only [List.cons_append] at ih
      simp only [List.cons_append, chain, ih]
      simp [link, List.getLast_cons (show b :: x ≠ [] by simp)]

theorem circle_append {M : ℕ} (x y : List (Signed M)) (hx : x ≠ []) (hy : y ≠ []) :
    circle (x ++ y) = chain x ∪ chain y ∪ link x y ∪ link y x := by
  rw [circle, chain_append]
  simp [link, hx, hy, List.getLast_append_of_ne_nil _ hy, List.head_append_of_ne_nil hx]

theorem circle_rotate {M : ℕ} (x y : List (Signed M)) : circle (x ++ y) = circle (y ++ x) := by
  by_cases hx : x = []
  · simp [hx]
  by_cases hy : y = []
  · simp [hy]
  rw [circle_append x y hx hy, circle_append y x hy hx]
  ac_rfl

private theorem rotated_circle {M : ℕ} {x y : List (Signed M)} (h : Rotated x y) :
    circle x = circle y := by
  obtain ⟨k, _, rfl⟩ := h
  rw [circle_rotate, List.take_append_drop]

theorem reverse_link {M : ℕ} (x y : List (Signed M)) :
    link (ReverseSigned x) (ReverseSigned y) = link y x := by
  by_cases hx : x = []
  · simp [hx, link, ReverseSigned]
  by_cases hy : y = []
  · simp [hy, link, ReverseSigned]
  have hx' : ReverseSigned x ≠ [] := by simp [ReverseSigned, hx]
  have hy' : ReverseSigned y ≠ [] := by simp [ReverseSigned, hy]
  rw [link, dite_eq_left ⟨hx', hy'⟩, link, dite_eq_left ⟨hy, hx⟩]
  unfold ReverseSigned
  rw [List.getLast_map, List.head_map, List.getLast_reverse, List.head_reverse]
  simp [Joint]
  exact Finset.pair_comm _ _

theorem reverse_chain {M : ℕ} (x : List (Signed M)) :
    chain (ReverseSigned x) = chain x := by
  induction x with
  | nil => simp [chain, ReverseSigned]
  | cons a x ih =>
    have he : ReverseSigned (a :: x) = ReverseSigned x ++ ReverseSigned [a] := by
      simp [ReverseSigned]
    rw [he, chain_append, reverse_link, ih]
    conv_rhs => rw [show a :: x = [a] ++ x by rfl, chain_append]
    simp [ReverseSigned, chain]

theorem same_adj {M : ℕ} (g h : Genome M) (he : SameCircular g h) : Adj g = Adj h := by
  rw [adj_circle, adj_circle]
  rcases he with hs | hs
  · exact rotated_circle hs
  rw [← rotated_circle hs, circle, circle, reverse_chain, reverse_link]

end LongEdgeParsimonyProof
