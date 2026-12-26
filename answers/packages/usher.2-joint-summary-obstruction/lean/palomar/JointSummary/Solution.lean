import JointSummary.Main

open scoped Classical

namespace JointSummaryChallenge
open JointSummary
open scoped BigOperators

theorem fitch_eq_sankoff (t : Tree) (p : Bool) :
    edgeCost (evaluate t) p = sankoff t p := by
  exact JointSummary.fitch_eq_sankoff t p

theorem reference_context_score (t : Tree) :
    (evaluate (referenceContext t)).cost = rootScore t := by
  exact JointSummary.reference_context_score t

theorem histogram_equal {n : ℕ} (S : Finset (Fin n))
    (i : Fin n) (hi : i ∉ S) (pattern : Site n) :
    evenSum (fun x => if sameOn S x pattern then 1 else 0) =
    oddSum (fun x => if sameOn S x pattern then 1 else 0) := by
  exact JointSummary.histogram_equal S i hi pattern

theorem signatures_equal (n : ℕ) : evenSignature n = oddSignature n := by
  exact JointSummary.signatures_equal n

theorem signedStats_succ (base : Site 4 → Tree) (k : ℕ) :
    signedStats base (k + 1) = signedStep (signedStats base k) := by
  exact JointSummary.signedStats_succ base k

theorem plainStats_succ (base : Site 4 → Tree) (k : ℕ) :
    plainStats base (k + 1) = plainStep (plainStats base k) := by
  exact JointSummary.plainStats_succ base k

theorem base_stats :
    signedStats combFour 0 = ⟨-1, -1, 2, 2⟩ ∧
    signedStats balancedFour 0 = ⟨-3, -3, 6, 2⟩ ∧
    plainStats combFour 0 = ⟨5, 5, 6, 18⟩ ∧
    plainStats balancedFour 0 = ⟨5, 5, 6, 18⟩ := by
  exact JointSummary.base_stats 

theorem rank_reversal (k : ℕ) :
    evenGap k ^ 2 = 1 ∧ oddGap k = -evenGap k ∧
    evenGap k * oddGap k = -1 := by
  exact JointSummary.rank_reversal k

theorem no_summary_decoder (k : ℕ) :
    ¬∃ decode : (Fin (k + 4) → Site (k + 4) → ℤ) → ℤ,
      decode (evenSignature (k + 4)) = evenGap k ∧
      decode (oddSignature (k + 4)) = oddGap k := by
  exact JointSummary.no_summary_decoder k

theorem no_summary_rank_decoder (k : ℕ) :
    ¬∃ decode : (Fin (k + 4) → Site (k + 4) → ℤ) → Prop,
      (decode (evenSignature (k + 4)) ↔ evenGap k < 0) ∧
      (decode (oddSignature (k + 4)) ↔ oddGap k < 0) := by
  exact JointSummary.no_summary_rank_decoder k

theorem repeated_rank_reversal (k : ℕ) (m : ℤ) :
    (m * evenGap k) * (m * oddGap k) = -(m ^ 2) := by
  exact JointSummary.repeated_rank_reversal k m

end JointSummaryChallenge
