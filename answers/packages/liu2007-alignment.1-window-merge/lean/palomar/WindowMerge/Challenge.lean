import WindowMerge.Model

open scoped BigOperators
open WindowMerge

namespace WindowMergeChallenge

theorem native_unit_metric {α : Type} [DecidableEq α] (x y : Option α) :
    p x y = (if x.isSome then 1 else 0) + (if y.isSome then 1 else 0) -
      (if x = y then 0 else 3) := by
  sorry

theorem duplicate_compression {α : Type} [DecidableEq α] {r t : ℕ}
    (X : List (Block α r)) (Y : List (Block α t)) (A : Joint α r t)
    (allowed : mergeAllowed false X Y A) :
    ∃ B, mergeAllowed true X Y B ∧ jointScore A ≤ jointScore B := by
  sorry

theorem optimal_fragments_already_synchronized {α : Type} [DecidableEq α] {r t : ℕ}
    (X : List (Block α r)) (Y : List (Block α t)) (A : Joint α r t)
    (allowed : mergeAllowed false X Y A)
    (best : ∀ B, mergeAllowed false X Y B → jointScore B ≤ jointScore A) :
    mergeAllowed true X Y A := by
  sorry

theorem window_monotonicity {α : Type} {r t : ℕ}
    (X X' : List (Block α r)) (Y Y' : List (Block α t)) (A : Joint α r t)
    (wx : Widen X X') (wy : Widen Y Y') (allowed : mergeAllowed false X Y A) :
    mergeAllowed false X' Y' A := by
  sorry

theorem product_path_iff {σ τ α : Type} {r t : ℕ}
    (X : σ → Col α r → σ → Prop) (Y : τ → Col α t → τ → Prop)
    (hx : ∀ i c j, X i c j → occupied c = true)
    (hy : ∀ i c j, Y i c j → occupied c = true)
    (start finish : σ × τ) (A : Joint α r t) :
    Walk (ProductEdge X Y) start A finish ↔
      (∀ c ∈ A, occupied c.1 = true ∨ occupied c.2 = true) ∧
      Walk X start.1 (left A) finish.1 ∧ Walk Y start.2 (right A) finish.2 := by
  sorry

theorem product_optimum {σ τ α : Type} [DecidableEq α] {r t : ℕ}
    (X : σ → Col α r → σ → Prop) (Y : τ → Col α t → τ → Prop)
    (xs : List (Block α r)) (ys : List (Block α t))
    (hx : ∀ i c j, X i c j → occupied c = true)
    (hy : ∀ i c j, Y i c j → occupied c = true)
    (start finish : σ × τ)
    (emitX : ∀ A, Walk X start.1 A finish.1 ↔ Emits true xs A)
    (emitY : ∀ A, Walk Y start.2 A finish.2 ↔ Emits true ys A)
    (v : ℤ) :
    optimalValue (fun A : Joint α r t => Walk (ProductEdge X Y) start A finish) v ↔
      optimalValue (mergeAllowed false xs ys) v := by
  sorry

theorem split_around_window {α : Type} {r t : ℕ}
    (pre post : List (Block α r)) (W : Words α r)
    (locked : Aln α t) (A : Joint α r t) :
    mergeAllowed true (pre ++ [.window W] ++ post) (locked.map Block.locked) A ↔
      ∃ B C D : Joint α r t, ∃ P Q R : Aln α t,
        A = B ++ C ++ D ∧ locked = P ++ Q ++ R ∧
        mergeAllowed true pre (P.map Block.locked) B ∧
        mergeAllowed true [.window W] (Q.map Block.locked) C ∧
        mergeAllowed true post (R.map Block.locked) D := by
  sorry

theorem vertex_count {d : ℕ} (length : Fin d → ℕ) :
    Fintype.card ((i : Fin d) → Fin (length i + 1)) = ∏ i, (length i + 1) := by
  sorry

theorem ant_group_factor {g : ℕ} (n : Fin g → ℕ) (b : ℕ) (cap : ∀ i, n i ≤ b) :
    (∑ i, (n i)^2) ≤ b * (∑ i, n i) := by
  sorry

theorem group_optima_unique (r t : ℕ) (hr : 0 < r) (ht : 0 < t) :
    (∀ A, legal A (witnessX r) →
      ((A.map singleScore).sum ≤ singleScore (xColumn r) ∧
        ((A.map singleScore).sum = singleScore (xColumn r) → A = [xColumn r]))) ∧
    (∀ A, legal A (witnessY t) →
      ((A.map singleScore).sum ≤ ((yColumns t).map singleScore).sum ∧
        ((A.map singleScore).sum = ((yColumns t).map singleScore).sum → A = yColumns t))) := by
  sorry

theorem witness_unrestricted (r t : ℕ) (hr : 0 < r) (ht : 0 < t) :
    optimalValue (unrestricted (witnessX r) (witnessY t))
      (base r t + max 0 (3 * (r : ℤ) * ((r : ℤ) - (t : ℤ)))) := by
  sorry

theorem witness_frozen (r t : ℕ) (hr : 0 < r) (ht : 0 < t) :
    optimalValue (mergeAllowed false (frozenX r) (frozenY t))
      (base r t + 3 * (r : ℤ) * ((r : ℤ) - (t : ℤ))) := by
  sorry

theorem witness_reopened (r t : ℕ) (hr : 0 < r) (ht : 0 < t) :
    optimalValue (mergeAllowed true [.window (witnessX r)] (frozenY t))
      (base r t + max 0 (3 * (r : ℤ) * ((r : ℤ) - (t : ℤ)))) := by
  sorry

end WindowMergeChallenge
