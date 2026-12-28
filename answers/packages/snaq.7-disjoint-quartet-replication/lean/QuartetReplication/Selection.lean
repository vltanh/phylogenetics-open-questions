module

public import QuartetReplication.EValues

@[expose] public section

open Finset Real
open scoped Classical

namespace QuartetReplication

variable {I K Ω : Type*} [finiteI : Fintype I] [finiteK : Fintype K] [finiteΩ : Fintype Ω]

omit finiteI finiteK finiteΩ in
theorem selection_le (cap d : ℕ) (accept : ℕ → Prop) (hd : d ≤ cap) (ha : accept d) :
    selectRank cap accept ≤ d := by
  unfold selectRank
  apply min'_le
  exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hd), ha⟩)

omit finiteI finiteK finiteΩ in
theorem selection_lower (cap d : ℕ) (accept : ℕ → Prop) (hd : d ≤ cap)
    (ha : ∀ j < d, ¬accept j) : d ≤ selectRank cap accept := by
  unfold selectRank
  apply le_min'
  intro j hj
  rcases mem_union.mp hj with he | he
  · exact le_of_not_gt fun h => ha j h (mem_filter.mp he).2
  · rw [mem_singleton.mp he]
    exact hd.trans (Nat.le_succ cap)

theorem anytime_contrast (law : List Ω → Ω → ℝ) (w : I → ℝ) (Y : I → Ω → K)
    (q : List Ω → I → K → ℝ) (r : I → K → ℝ) (b : ℝ) (flag : List Ω → Bool)
    (hp : ∀ h ω, 0 ≤ law h ω) (hw : ∀ i, 0 ≤ w i) (hws : ∑ i, w i = 1)
    (hr : ∀ i x, 0 < r i x) (hY : ∀ h i x, reportMass (law h) Y i x = r i x)
    (hq0 : ∀ h i x, 0 < q h i x) (hq : ∀ h i, ∑ x, q h i x = 1)
    (hf : ∀ h, flag h = true → b ≤ predictionScore w Y q h - fitScore w Y r h)
    (n : ℕ) : crossingMass law flag n [] ≤ exp (-b) := by
  have hs (h : List Ω) :
      ∑ ω, law h ω * exp (logCapital w Y q r (ω :: h)) ≤ exp (logCapital w Y q r h) := by
    simp only [logCapital, exp_add]
    simp_rw [mul_left_comm _ (exp (logCapital w Y q r h))]
    rw [← mul_sum]
    exact mul_le_of_le_one_right (exp_pos _).le
      (exponential_step (law h) Y w (q h) r (hp h) hw hws hr (hY h) (hq0 h) (hq h))
  have hit (h : List Ω) (f : flag h = true) : b ≤ logCapital w Y q r h := by
    rw [score_difference w Y q r hq0 hr]
    exact hf h f
  have c := crossing_budget law flag (logCapital w Y q r) b hp hs hit n []
  rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos b)]
  simpa only [logCapital, exp_zero] using c

theorem anytime_selection (law : List Ω → Ω → ℝ) (w : I → ℝ) (Y : I → Ω → K)
    (q : List Ω → I → K → ℝ) (r : I → K → ℝ) (b : ℝ)
    (family : ℕ → (I → K → ℝ) → Prop) (cap d n : ℕ) (hd : d ≤ cap)
    (hmem : family d r)
    (hp : ∀ h ω, 0 ≤ law h ω) (hw : ∀ i, 0 ≤ w i) (hws : ∑ i, w i = 1)
    (hr : ∀ i x, 0 < r i x) (hY : ∀ h i x, reportMass (law h) Y i x = r i x)
    (hq0 : ∀ h i x, 0 < q h i x) (hq : ∀ h i, ∑ x, q h i x = 1) :
    crossingMass law (excessFlag family cap d w Y q b) n [] ≤ exp (-b) := by
  apply anytime_contrast law w Y q r b _ hp hw hws hr hY hq0 hq
  intro h hf
  simp only [excessFlag, decide_eq_true_eq] at hf
  exact le_of_not_gt fun he => not_lt_of_ge
    (selection_le cap d _ hd ⟨r, hmem, he⟩) hf

end QuartetReplication
