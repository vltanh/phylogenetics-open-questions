module
public import IMAC.Defs

@[expose] public section
namespace IMAC
open scoped BigOperators

/-- Finite coupling error is at most its probability of disagreement. -/
theorem finite_coupling_bound {Ω : Type*} [Fintype Ω] (p f g : Ω → ℝ)
    (bad : Ω → Prop) [DecidablePred bad]
    (hp : ∀ ω, 0 ≤ p ω)
    (hf : ∀ ω, 0 ≤ f ω ∧ f ω ≤ 1)
    (hg : ∀ ω, 0 ≤ g ω ∧ g ω ≤ 1)
    (heq : ∀ ω, ¬bad ω → f ω=g ω) :
    |∑ ω, p ω*(f ω-g ω)| ≤ ∑ ω, if bad ω then p ω else 0 := by
  rw [abs_le]
  constructor
  · rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro ω hω
    by_cases hb : bad ω
    · simp only [if_pos hb]
      have h : (-1 : ℝ) ≤ f ω-g ω := by linarith [(hf ω).1, (hg ω).2]
      simpa using mul_le_mul_of_nonneg_left h (hp ω)
    · simp [hb, heq ω hb]
  · apply Finset.sum_le_sum
    intro ω hω
    by_cases hb : bad ω
    · simp only [if_pos hb]
      have h : f ω-g ω ≤ (1 : ℝ) := by linarith [(hf ω).2, (hg ω).1]
      simpa using mul_le_mul_of_nonneg_left h (hp ω)
    · simp [hb, heq ω hb]

/-- Mixtures of exponential no-jump probabilities have a uniform rate bound. -/
theorem jump_mixture_bound {Ω : Type*} [Fintype Ω] (p rate : Ω → ℝ)
    (R h : ℝ) (hp : ∀ ω, 0 ≤ p ω) (hnorm : ∑ ω, p ω=1)
    (hrate : ∀ ω, rate ω ≤ R) (hh : 0 ≤ h) :
    (∑ ω, p ω*(1-Real.exp (-rate ω*h))) ≤ R*h := by
  calc
    _ ≤ ∑ ω, p ω*(R*h) := by
      apply Finset.sum_le_sum
      intro ω hω
      apply mul_le_mul_of_nonneg_left _ (hp ω)
      have he := Real.add_one_le_exp (-rate ω*h)
      have hm := mul_le_mul_of_nonneg_right (hrate ω) hh
      linarith
    _ = R*h := by rw [← Finset.sum_mul, hnorm, one_mul]


/-- All nonnegative inverse roots lie in an interval of width at most one. -/
theorem inverse_root_range {d t b : ℝ} (ht : 0 ≤ t) (hb : 0 ≤ b)
    (hb1 : b ≤ 1) (heq : t+b=d) : max 0 (d-1) ≤ t ∧ t ≤ d := by
  constructor
  · exact max_le ht (by linarith)
  · linarith

/-- An approximate correction certifies equation residual, not parameter error. -/
theorem residual_transfer {t b bHat d ε ρ : ℝ}
    (hb : |bHat-b| ≤ ε) (hr : |t+bHat-d| ≤ ρ) :
    |t+b-d| ≤ ρ+ε := by
  calc
    |t+b-d| = |(t+bHat-d)+(b-bHat)| := by congr 1; ring
    _ ≤ |t+bHat-d|+|b-bHat| := abs_add_le _ _
    _ ≤ ρ+ε := by rw [abs_sub_comm b bHat]; exact add_le_add hr hb

/-- A uniform bias error and a Lipschitz bound produce a cover of every root.
No monotonicity or uniqueness hypothesis is used. -/
theorem grid_root_cover (f fHat : ℝ → ℝ) {t g d ε K h : ℝ}
    (hroot : f t=d) (happrox : |fHat g-f g| ≤ ε)
    (hlip : |f g-f t| ≤ K*|g-t|) (hK : 0 ≤ K)
    (hgrid : |g-t| ≤ h) : |fHat g-d| ≤ ε+K*h := by
  calc
    |fHat g-d| = |(fHat g-f g)+(f g-f t)| := by rw [hroot]; congr 1; ring
    _ ≤ |fHat g-f g|+|f g-f t| := abs_add_le _ _
    _ ≤ ε+K*|g-t| := add_le_add happrox hlip
    _ ≤ ε+K*h := add_le_add le_rfl (mul_le_mul_of_nonneg_left hgrid hK)

/-- A point with too large an approximate residual is provably not a root. -/
theorem exclude_grid_point (f fHat : ℝ → ℝ) {g d ε : ℝ}
    (happrox : |fHat g-f g| ≤ ε) (hbad : ε < |fHat g-d|) : f g ≠ d := by
  intro h
  rw [h] at happrox
  linarith
end IMAC
