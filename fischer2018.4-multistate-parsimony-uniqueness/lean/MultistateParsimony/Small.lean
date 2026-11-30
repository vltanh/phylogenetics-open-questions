import MultistateParsimony.Score

namespace MultistateParsimony
open Finset

set_option maxRecDepth 200000
set_option maxHeartbeats 0

/-- A binary five-taxon tree consists of two disjoint cherries and the
remaining leaf. This is the complete finite primitive split representation. -/


/-- All fifteen five-taxon trees are retained, not just one tree shape. -/
theorem five_tree_count : fiveCherries.card = 15 := by decide

/-- The finite strengthening is in oriented counts, exactly like the general
incidence theorem. It contains all 225 ordered pairs, including equal trees. -/
theorem five_witness_certificate :
    ∀ P ∈ fiveCherries, ∀ Q ∈ fiveCherries,
      2 * (missing (fiveSystem P) (fiveSystem Q)).card ≤
        (witnesses (fiveSystem Q) (fiveSystem P)).card := by decide

theorem five_split_and_deck_counts :
    ∀ P ∈ fiveCherries,
      (fiveSystem P).card = 14 ∧ (deck (fiveSystem P)).card = 60 := by decide

/-- The last ternary base case, with every interface premise explicit. -/
theorem multistate_unique_five {γ : Type*} [DecidableEq γ]
    (P Q : Finset (Finset (Fin 5))) (hP : P ∈ fiveCherries) (hQ : Q ∈ fiveCherries)
    (p : ScoreInterface (fiveSystem P) (fiveSystem Q) γ)
    (hd : 0 < (missing (fiveSystem P) (fiveSystem Q)).card)
    (r : ℕ) (hr : 3 ≤ r) : 0 < labelledDifference p r := by
  have hw := five_witness_certificate P hP Q hQ
  have hb := score_gap_bound p r hr
  have hc : 0 < (r.choose 2 : ℤ) := by
    exact_mod_cast (Nat.choose_pos (by omega : 2 ≤ r))
  have hwz : 2 * ((missing (fiveSystem P) (fiveSystem Q)).card : ℤ) ≤
      (witnesses (fiveSystem Q) (fiveSystem P)).card := by exact_mod_cast hw
  have hdz : (0 : ℤ) < (missing (fiveSystem P) (fiveSystem Q)).card := by exact_mod_cast hd
  have hrz : (1 : ℤ) ≤ (r : ℤ) - 2 := by omega
  have wn : (0 : ℤ) ≤ (witnesses (fiveSystem Q) (fiveSystem P)).card := by positivity
  have hp : 0 < ((r : ℤ) - 2) *
      (witnesses (fiveSystem Q) (fiveSystem P)).card -
      (missing (fiveSystem P) (fiveSystem Q)).card := by
    have hh := mul_le_mul_of_nonneg_right hrz wn
    nlinarith
  exact lt_of_lt_of_le (mul_pos hc hp) hb

/- The four-taxon obstruction is evaluated by the concrete Fitch recursion,
   not supplied as a score interface. -/





theorem quartet_pattern_certificate :
    (∀ f ∈ quartetBinary, quartetScore 0 f = 2) ∧
    (∀ q : Fin 3, ∀ f ∈ quartetTernary, quartetScore q f = 2) ∧
    (∀ q : Fin 3, q ≠ 0 →
      (∑ f ∈ quartetBinary, ((quartetScore q f : ℤ) - quartetScore 0 f)) = -1) := by
  decide

theorem quartet_exact_gap (r : ℕ) (q : Fin 3) (hq : q ≠ 0) :
    quartetGap r q = -2 * (r.choose 2 : ℤ) := by
  have hb := quartet_pattern_certificate.2.2 q hq
  have ht : (∑ f ∈ quartetTernary,
      ((quartetScore q f : ℤ) - quartetScore 0 f)) = 0 := by
    apply Finset.sum_eq_zero
    intro f hf
    rw [quartet_pattern_certificate.2.1 q f hf,
      quartet_pattern_certificate.2.1 0 f hf]
    norm_num
  simp only [quartetGap,hb,ht]
  ring

theorem quartet_strict_failure (r : ℕ) (hr : 2 ≤ r) (q : Fin 3) (hq : q ≠ 0) :
    quartetGap r q < 0 := by
  rw [quartet_exact_gap r q hq]
  have hc : 0 < (r.choose 2 : ℤ) := by exact_mod_cast Nat.choose_pos hr
  nlinarith

theorem quartet_low_score_certificate :
    quartetScore 0 quartetSourceSplit = 1 ∧
    ∀ q : Fin 3, q ≠ 0 → quartetScore q quartetSourceSplit = 2 := by decide

/-- Constants and terminal splits have zero score difference; this adds the
one internal source split and proves the complete at-most-two quartet tie. -/
theorem quartet_at_most_two_tie (r : ℕ) (q : Fin 3) (hq : q ≠ 0) :
    quartetAtMostTwoGap r q = 0 := by
  unfold quartetAtMostTwoGap
  rw [quartet_exact_gap r q hq,quartet_low_score_certificate.1,
    quartet_low_score_certificate.2 q hq]
  norm_num <;> ring

end MultistateParsimony
