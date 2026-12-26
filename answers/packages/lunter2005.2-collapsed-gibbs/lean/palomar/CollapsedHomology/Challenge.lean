module

public import CollapsedHomology.Defs

set_option autoImplicit false

public section

namespace CollapsedHomology

open scoped BigOperators
open Classical

theorem exact_lock_criterion {k : ℕ} (W : Window k) (R : Finset (Label k))
    (H J : Homology k) (hH : partitionOf H R) (hJ : partitionOf J R) :
    locks W J = locks W H ↔ ∀ C ∈ J, allowedBlock (locks W H) C := by
  sorry

theorem canonical_projection {Path History Output : Type} [DecidableEq Output]
    (representative : Path ≃ History) (mass : History → ℝ)
    (emit : History → Output) (target : Output) :
    (∑' p : Path, if emit (representative p) = target then mass (representative p) else 0) =
      ∑' h : History, if emit h = target then mass h else 0 := by
  sorry

theorem silent_closure {S : Type} [Fintype S] [DecidableEq S]
    (E : MatrixOn S) (c : ℝ) (hc : 0 ≤ c ∧ c < 1)
    (hE : ∀ s t, 0 ≤ E s t) (hRows : ∀ s, ∑ t, E s t ≤ c) :
    (∀ s t, Summable (fun n : ℕ => (E^n) s t)) ∧
      silentFold E = 1 + E * silentFold E := by
  sorry

theorem normalize_next_batches {k : ℕ} {S : Type} [Fintype S]
    (advance : Prefix k → Batch k → MatrixOn S)
    (after : Prefix k → Batch k → Prefix k)
    (suffix : Prefix k → Weights S) (p : Prefix k) (alpha : Weights S)
    (allowed : Finset (Batch k)) (hPositive : 0 < dot alpha (suffix p))
    (hBackward : ∀ s, suffix p s =
      ∑ b ∈ allowed, ∑ t, advance p b s t * suffix (after p b) t) :
    ∑ b ∈ allowed, chosenWeight advance after suffix p alpha b / dot alpha (suffix p) = 1 := by
  sorry

theorem batch_probability {k : ℕ} {S : Type} [Fintype S]
    (advance : Prefix k → Batch k → MatrixOn S)
    (after : Prefix k → Batch k → Prefix k)
    (suffix : Prefix k → Weights S) (last p : Prefix k) (alpha : Weights S) (bs : List (Batch k))
    (hPath : feasibleTranscript advance after suffix last p alpha bs) :
    transcriptProb advance after suffix p alpha bs =
      transcriptMass advance after (suffix last) p alpha bs / dot alpha (suffix p) := by
  sorry

theorem heat_bath_balance {H L : Type} [Fintype H] [DecidableEq L]
    (lockOf : H → L) (pi : H → ℝ) (h j : H) :
    pi h * heatBath lockOf pi h j = pi j * heatBath lockOf pi j h := by
  sorry

theorem prefix_record_injective {k : ℕ} (R : Finset (Label k)) (L : Homology k)
    (p q : Prefix k) (hp : prefixState R L p) (hq : prefixState R L q)
    (hLocked : lockedPrefix L p = lockedPrefix L q)
    (hFree : freePrefix R L p = freePrefix R L q)
    (_hIndices : ∀ a ∈ R, 0 < a.2) :
    p = q := by
  sorry

theorem local_window_connectivity {k : ℕ} (R : Finset (Label k)) (H J : Homology k)
    (hH : legal H R) (hJ : legal J R) :
    Relation.ReflTransGen (fun H' J' : Homology k =>
      legal H' R ∧ legal J' R ∧ neighbors H' J') H J := by
  sorry

end CollapsedHomology
