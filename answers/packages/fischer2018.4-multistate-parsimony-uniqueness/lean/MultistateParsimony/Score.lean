import MultistateParsimony.Incidence
import MultistateParsimony.Partition

namespace MultistateParsimony

universe u v w
open Finset
variable {α : Type u} [Fintype α] [DecidableEq α]

/-- A finite sum version of the elementary fact that only a newly displayed
split can save one step on a binary score-two character. -/
theorem binary_loss_bound {S U : SplitSystem α} {γ : Type w} [DecidableEq γ]
    (p : ScoreInterface S U γ) :
    -((missing S U).card : ℤ) ≤ binaryDifference p := by
  have hpoint : ∀ A ∈ p.B,
      -(if A ∈ missing S U then (1 : ℤ) else 0) ≤ (p.binaryScore A : ℤ) - 2 := by
    intro A hA
    have hge := p.binary_ge_one A hA
    by_cases hm : A ∈ missing S U
    · simp only [if_pos hm]
      omega
    · have hne : p.binaryScore A ≠ 1 := by
        intro h
        exact hm (p.binary_one_split A hA h)
      simp only [if_neg hm]
      omega
  have hs := Finset.sum_le_sum hpoint
  have hc : (p.B.filter (fun A => A ∈ missing S U)).card ≤ (missing S U).card :=
    card_le_card (fun A hA => (mem_filter.mp hA).2)
  have hsum : (∑ A ∈ p.B, -(if A ∈ missing S U then (1 : ℤ) else 0)) =
      -((p.B.filter (fun A => A ∈ missing S U)).card : ℤ) := by
    rw [Finset.sum_neg_distrib]
    simp [Finset.filter_mem_eq_inter]
  rw [hsum] at hs
  dsimp [binaryDifference]
  omega

/-- At least half as many positive ternary partitions as oriented singleton
witnesses. The fiber hypothesis is the unique-singleton/orientation bridge. -/
theorem ternary_gain_bound {S U : SplitSystem α} {γ : Type w} [DecidableEq γ]
    (p : ScoreInterface S U γ) :
    ((witnesses U S).card : ℤ) ≤ 2 * ternaryDifference p := by
  let positive := p.C.filter (fun P => 3 ≤ p.ternaryScore P)
  have hcard : (witnesses U S).card ≤ 2 * positive.card := by
    have h := Finset.card_mul_le_card_mul
      (s := witnesses U S) (t := positive) (m := 1) (n := 2)
      (fun w P => p.witnessMap w = P)
      (fun w hw => by
        apply Finset.card_pos.mpr
        refine ⟨p.witnessMap w, mem_filter.mpr ⟨?_,rfl⟩⟩
        exact mem_filter.mpr ⟨p.witness_mem w hw,p.witness_gain w hw⟩)
      (fun P hP => by
        simpa only [Finset.bipartiteBelow] using p.witness_fiber P (mem_filter.mp hP).1)
    simpa [Nat.mul_comm] using h
  have hpoint : ∀ P ∈ p.C,
      (if 3 ≤ p.ternaryScore P then (1 : ℤ) else 0) ≤ (p.ternaryScore P : ℤ) - 2 := by
    intro P hP
    have hge := p.ternary_ge_two P hP
    split_ifs <;> omega
  have hs := Finset.sum_le_sum hpoint
  have he : (∑ P ∈ p.C, if 3 ≤ p.ternaryScore P then (1 : ℤ) else 0) =
      (positive.card : ℤ) := by simp [positive]
  rw [he] at hs
  dsimp [ternaryDifference]
  omega

theorem ternary_difference_nonnegative {S U : SplitSystem α} {γ : Type w}
    [DecidableEq γ] (p : ScoreInterface S U γ) : 0 ≤ ternaryDifference p := by
  apply Finset.sum_nonneg
  intro P hP
  have h := p.ternary_ge_two P hP
  omega

/-- Explicit quantitative result, in oriented counts. No optimized tree score
or global score inequality is supplied as a premise. -/
theorem score_gap_bound {S U : SplitSystem α} {γ : Type w} [DecidableEq γ]
    (p : ScoreInterface S U γ) (r : ℕ) (hr : 3 ≤ r) :
    (r.choose 2 : ℤ) *
      (((r : ℤ) - 2) * (witnesses U S).card - (missing S U).card) ≤
      labelledDifference p r := by
  have hb := binary_loss_bound p
  have ht := ternary_gain_bound p
  have hc : 0 ≤ (r.choose 2 : ℤ) := by positivity
  have hm : 0 ≤ (r : ℤ) - 2 := by omega
  unfold labelledDifference
  apply mul_le_mul_of_nonneg_left _ hc
  have ht' := mul_le_mul_of_nonneg_left ht hm
  nlinarith

/-- The complete parsimony score-interface consequence in the unrestricted
n>=6 range. The interface is explicit and uses only classical local facts. -/
theorem multistate_unique_six {S U : SplitSystem α} {γ : Type w} [DecidableEq γ]
    (p : ScoreInterface S U γ) (r : ℕ) (hr : 3 ≤ r)
    (hS : PairwiseCompatible S) (hn : 6 ≤ Fintype.card α)
    (hi : ∀ A ∈ missing S U, Internal A)
    (hd : 0 < (missing S U).card)
    (hdeck : (deck S).card = (deck U).card) :
    0 < labelledDifference p r := by
  have hw := witnesses_strictly_more S U hS hn hi hd hdeck
  have hb := score_gap_bound p r hr
  have hc : 0 < (r.choose 2 : ℤ) := by
    exact_mod_cast (Nat.choose_pos (by omega : 2 ≤ r))
  have hwz : ((missing S U).card : ℤ) < (witnesses U S).card := by exact_mod_cast hw
  have hrz : (1 : ℤ) ≤ (r : ℤ) - 2 := by omega
  have hnz : 0 ≤ ((witnesses U S).card : ℤ) := by positivity
  have hinside : 0 < ((r : ℤ) - 2) * (witnesses U S).card - (missing S U).card := by
    have hh := mul_le_mul_of_nonneg_right hrz (show (0 : ℤ) ≤ (witnesses U S).card by positivity)
    nlinarith
  exact lt_of_lt_of_le (mul_pos hc hinside) hb

/-- DNA and every alphabet of at least four states need only n>=5; this is
already forced by the general incidence count, with no finite base case. -/
theorem multistate_unique_four_states {S U : SplitSystem α} {γ : Type w}
    [DecidableEq γ] (p : ScoreInterface S U γ) (r : ℕ) (hr : 4 ≤ r)
    (hS : PairwiseCompatible S) (hn : 5 ≤ Fintype.card α)
    (hi : ∀ A ∈ missing S U, Internal A)
    (hd : 0 < (missing S U).card)
    (hdeck : (deck S).card = (deck U).card) :
    0 < labelledDifference p r := by
  have hw := split_deck_lower_bound S U hS hn hi
  rw [witness_card_symmetry S U hdeck] at hw
  have hfac : 2 ≤ Fintype.card α - 3 := by omega
  have hh := Nat.mul_le_mul_left (missing S U).card hfac
  have hdw : (missing S U).card ≤ (witnesses U S).card := by omega
  have hb := score_gap_bound p r (by omega)
  have hc : 0 < (r.choose 2 : ℤ) := by
    exact_mod_cast (Nat.choose_pos (by omega : 2 ≤ r))
  have hrz : (2 : ℤ) ≤ (r : ℤ) - 2 := by omega
  have hdwz : ((missing S U).card : ℤ) ≤ (witnesses U S).card := by exact_mod_cast hdw
  have hdz : (0 : ℤ) < (missing S U).card := by exact_mod_cast hd
  have hinside : 0 < ((r : ℤ) - 2) * (witnesses U S).card - (missing S U).card := by
    have hh := mul_le_mul_of_nonneg_right hrz (show (0 : ℤ) ≤ (witnesses U S).card by positivity)
    nlinarith
  exact lt_of_lt_of_le (mul_pos hc hinside) hb

end MultistateParsimony
