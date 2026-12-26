module

public import Mathlib

@[expose] public section

namespace QuartetConfidence

/-- The upper tail for the sum of independent Bernoulli trials. -/
def tail : List ℝ → ℕ → ℝ
  | _, 0 => 1
  | [], _ + 1 => 0
  | p :: ps, k + 1 => p * tail ps k + (1 - p) * tail ps (k + 1)

private theorem tail_range (ps : List ℝ) (hp : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1) (k : ℕ) :
    0 ≤ tail ps k ∧ tail ps k ≤ 1 := by
  induction ps generalizing k with
  | nil =>
    cases k <;> norm_num [tail]
  | cons p ps ih =>
    have ⟨p0, p1⟩ := hp p (by simp)
    have hp' (x : ℝ) (hx : x ∈ ps) := hp x (List.mem_cons_of_mem _ hx)
    cases k with
    | zero => norm_num [tail]
    | succ k =>
      have a := ih hp' k
      have b := ih hp' (k + 1)
      have rest := sub_nonneg.mpr p1
      simp only [tail]
      constructor
      · exact add_nonneg (mul_nonneg p0 a.1) (mul_nonneg rest b.1)
      · have first := mul_le_mul_of_nonneg_left a.2 p0
        have second := mul_le_mul_of_nonneg_left b.2 rest
        linarith

private theorem tail_antitone_step (ps : List ℝ)
    (hp : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1) (k : ℕ) :
    tail ps (k + 1) ≤ tail ps k := by
  induction ps generalizing k with
  | nil => cases k <;> norm_num [tail]
  | cons p ps ih =>
    have ⟨p0, p1⟩ := hp p (by simp)
    have hp' (x : ℝ) (hx : x ∈ ps) := hp x (List.mem_cons_of_mem _ hx)
    cases k with
    | zero => exact (tail_range (p :: ps) hp 1).2
    | succ k =>
      simp only [tail]
      exact add_le_add (mul_le_mul_of_nonneg_left (ih hp' k) p0)
        (mul_le_mul_of_nonneg_left (ih hp' (k + 1)) (sub_nonneg.mpr p1))

theorem bernoulli_tail_dominated (ps : List ℝ) (b : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hp : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ b) (k : ℕ) :
    tail ps k ≤ tail (List.replicate ps.length b) k := by
  induction ps generalizing k with
  | nil => simp
  | cons p ps ih =>
    have ⟨p0, pB⟩ := hp p (by simp)
    have hp' (x : ℝ) (hx : x ∈ ps) := hp x (List.mem_cons_of_mem _ hx)
    cases k with
    | zero => simp [tail]
    | succ k =>
      simp only [List.length_cons, List.replicate_succ, tail]
      let rest := List.replicate ps.length b
      have hrest (x : ℝ) (hx : x ∈ rest) : 0 ≤ x ∧ x ≤ 1 := by
        obtain rfl := List.eq_of_mem_replicate hx
        exact ⟨hb0, hb1⟩
      have ant := tail_antitone_step rest hrest k
      have initial :=
        add_le_add (mul_le_mul_of_nonneg_left (ih hp' k) p0)
          (mul_le_mul_of_nonneg_left (ih hp' (k + 1)) (by linarith : 0 ≤ 1 - p))
      exact initial.trans (by
        change p * tail rest k + (1 - p) * tail rest (k + 1) ≤
          b * tail rest k + (1 - b) * tail rest (k + 1)
        nlinarith [mul_nonneg (sub_nonneg.mpr pB) (sub_nonneg.mpr ant)])

theorem exclusion_requires_wrong_support (truth first second h : ℕ)
    (gap : h ≤ max first second - truth) : h ≤ first + second := by
  omega

theorem wrong_winner_requires_wrong_support (truth first second h : ℕ)
    (gap : h ≤ first - max truth second ∨ h ≤ second - max truth first) :
    h ≤ first + second := by
  omega

end QuartetConfidence
