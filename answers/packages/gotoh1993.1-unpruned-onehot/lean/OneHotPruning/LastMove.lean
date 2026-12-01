import OneHotPruning.Execution

namespace OneHotPruning

variable {M N : Type*} [Fintype M] [Fintype N]
    [DecidableEq M] [DecidableEq N]

/-- At an interior cell, inspect the latest consumed row on each side.
Both weak comparisons mean D; only the first means H; only the second means V.
For arbitrary signatures with neither bit this total function returns V, but
the one-column decoding theorem below never uses such an invalid pair. -/
noncomputable def decodedMove (s : Signature (M × N)) (m : M) (n : N) : Move := by
  classical
  exact if (m, n) ∈ s.lo then
    (if (m, n) ∈ s.hi then .D else .H)
  else .V

/-- The new row of the first profile, if the move consumes one. -/
def newRowA (d : Move) (m : M) : Option M :=
  match d with
  | .H | .D => some m
  | .V => none

/-- The new row of the second profile, if the move consumes one. -/
def newRowB (d : Move) (n : N) : Option N :=
  match d with
  | .H => none
  | .V | .D => some n

/-- The overwritten latest-row pair recovers the actual generating move.
This proves H/V/D correspondence from the literal signature update. -/
theorem decoded_advance (s : Signature (M × N)) (m : M) (n : N) (d : Move) :
    decodedMove (advanceSignature s (newRowA d m) (newRowB d n)) m n = d := by
  classical
  cases d <;> simp [decodedMove, advanceSignature, newRowA, newRowB]

/-- The same recovery holds for actual last-letter timestamps.  The new clock
strictly exceeds every old letter time, exactly as in one source output column. -/
theorem timestamp_last_direction (a : M → ℕ) (b : N → ℕ)
    (m : M) (n : N) (d : Move) (clock : ℕ)
    (ha : ∀ i, a i ≤ clock) (hb : ∀ j, b j ≤ clock) :
    decodedMove
      (timeSignature (advanceTimes a (newRowA d m) clock)
        (advanceTimes b (newRowB d n) clock)) m n = d := by
  rw [timeSignature_advance a b (newRowA d m) (newRowB d n) clock ha hb]
  exact decoded_advance _ m n d

/-- At the same cell the latest row indices are fixed.  Thus equal signatures
generated there cannot hide different final move classes. -/
theorem generated_direction_unique (s r : Signature (M × N))
    (m : M) (n : N) (d e : Move)
    (heq : advanceSignature s (newRowA d m) (newRowB d n) =
      advanceSignature r (newRowA e m) (newRowB e n)) : d = e := by
  have h := congrArg (fun q => decodedMove q m n) heq
  simpa only [decoded_advance] using h

/-- Signature merging preserves the source's prohibition of adjacent HV and VH.
At boundary cells the nonzero consumed coordinate already fixes the last move. -/
theorem generated_allowed_successors (s r : Signature (M × N))
    (m : M) (n : N) (d e next : Move)
    (heq : advanceSignature s (newRowA d m) (newRowB d n) =
      advanceSignature r (newRowA e m) (newRowB e n)) :
    allowed [d, next] ↔ allowed [e, next] := by
  rw [generated_direction_unique s r m n d e heq]

end OneHotPruning
