module
public import ProjectionMoves.Search
public section

namespace ProjectionMovesChallenge
open ProjectionMoves

theorem pair_budget {P : Type*} [Fintype P] [DecidableEq P] (cost opt : P → ℕ)
    (lower : ∀ p, opt p ≤ cost p) (U : ℕ) (upper : ∑ p,cost p ≤ U)
    (p : P) (r : ℕ) (throughCell : r ≤ cost p) :
    r + (∑ j ∈ Finset.univ.erase p,opt j) ≤ U := by
  exact ProjectionMoves.pair_budget cost opt lower U upper p r throughCell

theorem local_iff {I} (N : Cell I) (B : I → I → ℕ → ℕ → Prop) (x : Cell I) (m : Mask I)
    (current : cellOK N B x) :
    cellOK N B (bump x m) ↔
      model (fun i => x i=N i) (forces B x) (conflict B x) (fun i => m i=true) := by
  exact ProjectionMoves.local_iff N B x m current

theorem edge_iff {I} (N : Cell I) (B : I → I → ℕ → ℕ → Prop) (x : Cell I) (m : Mask I)
    (h : cellOK N B x) : edge N B x m ↔ nextModels N B x m := by
  exact ProjectionMoves.edge_iff N B x m h

theorem path_iff {I} (N : Cell I) (B : I → I → ℕ → ℕ → Prop)
    (x : Cell I) (p : List (Mask I)) (y : Cell I) (h : cellOK N B x) :
    Walk (edge N B) x p y ↔ Walk (nextModels N B) x p y := by
  exact ProjectionMoves.path_iff N B x p y h

theorem prefix_iff {I} (ban : I → Prop) (imp clashes : I → I → Prop) (pos neg : I → Prop) :
    feasible ban imp clashes pos neg ↔
      (∀ i, closure imp pos i → ¬ban i ∧ ¬neg i) ∧
        ∀ i j, closure imp pos i → closure imp pos j → ¬clashes i j := by
  exact ProjectionMoves.prefix_iff ban imp clashes pos neg

theorem enumerate_iff {I} [DecidableEq I] (ban : I → Prop) (imp clashes : I → I → Prop)
    (todo : List I) (pos neg m : Finset I)
    (cover : ∀ i, i ∈ todo ∨ i ∈ pos ∨ i ∈ neg) :
    m ∈ enumerate ban imp clashes todo pos neg ↔
      model ban imp clashes (· ∈ m) ∧ agrees (· ∈ pos) (· ∈ neg) (· ∈ m) := by
  exact ProjectionMoves.enumerate_iff ban imp clashes todo pos neg m cover

theorem prefix_bound (solutions : Finset (List Bool)) (k : ℕ) :
    (prefixSet solutions k).card ≤ solutions.card*(k+1) := by
  exact ProjectionMoves.prefix_bound solutions k

theorem diagonal_moves {I} [Nonempty I] (L t : ℕ) (inside : t<L) (m : Mask I) :
    edge (fun _ : I => L) (fun _ _ a b => a=b) (fun _ => t) m ↔ ∀ i, m i=true := by
  exact ProjectionMoves.diagonal_moves L t inside m

end ProjectionMovesChallenge
