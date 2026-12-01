import Mathlib

-- BEGIN SHARED DEFINITIONS
namespace BurstPipes

open scoped BigOperators

/-- A probability distribution on a finite type, represented by real masses. -/
structure Law (A : Type*) [Fintype A] where
  mass : A → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  total : ∑ x, mass x = 1

section LawOperations

variable {A B : Type*} [Fintype A] [Fintype B]

noncomputable def tensor (p : Law A) (q : Law B) : Law (A × B) where
  mass z := p.mass z.1 * q.mass z.2
  nonneg z := mul_nonneg (p.nonneg _) (q.nonneg _)
  total := by
    simp only [Fintype.sum_prod_type, ← Finset.mul_sum, q.total, mul_one, p.total]

noncomputable def mix (w : Law A) (p : A → Law B) : Law B where
  mass y := ∑ x, w.mass x * (p x).mass y
  nonneg y := Finset.sum_nonneg fun x _ => mul_nonneg (w.nonneg _) ((p x).nonneg _)
  total := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, Law.total, mul_one]

end LawOperations

noncomputable def l1 {A : Type*} [Fintype A] (p q : Law A) : ℝ :=
  ∑ x, |p.mass x - q.mass x|

noncomputable def tv {A : Type*} [Fintype A] (p q : Law A) : ℝ :=
  l1 p q / 2

/-- Squared Hellinger distance, without the optional factor one half. -/
noncomputable def hsq {A : Type*} [Fintype A] (p q : Law A) : ℝ :=
  ∑ x, (Real.sqrt (p.mass x) - Real.sqrt (q.mass x)) ^ 2

noncomputable def affinity {A : Type*} [Fintype A] (p q : Law A) : ℝ :=
  ∑ x, Real.sqrt (p.mass x) * Real.sqrt (q.mass x)

noncomputable def resetMass {A : Type*} [Fintype A] [DecidableEq A]
    (π : Law A) (α : ℝ) (x y : A) : ℝ :=
  (1 - α) * π.mass y + α * (if x = y then 1 else 0)

section Channels

variable {A : Type*} [Fintype A] [DecidableEq A]

noncomputable def point (x : A) : Law A where
  mass y := if x = y then 1 else 0
  nonneg y := by split_ifs <;> norm_num
  total := by simp

noncomputable def reset (π : Law A) (α : ℝ) (hα : 0 ≤ α) (hα' : α ≤ 1)
    (x : A) : Law A where
  mass := resetMass π α x
  nonneg y := add_nonneg (mul_nonneg (sub_nonneg.mpr hα') (π.nonneg _))
    (mul_nonneg hα (by split_ifs <;> norm_num))
  total := by
    simp only [resetMass, Finset.sum_add_distrib, ← Finset.mul_sum, π.total]
    simp

noncomputable def chain (π : Law A) (retention : ℝ) (hRetention : 0 ≤ retention) (hRetention' : retention ≤ 1) :
    ℕ → A → Law A
  | 0, x => point x
  | n + 1, x => mix (chain π retention hRetention hRetention' n x) (reset π retention hRetention hRetention')

end Channels

/-- A finite constant; no uniformity over arbitrarily small stationary masses is asserted. -/
noncomputable def stationaryCost {A : Type*} [Fintype A] (π : Law A) : ℝ :=
  ∑ x, (π.mass x)⁻¹

/-- Nested pairs avoid any convention about vector indexing. -/
def Word (A : Type*) : ℕ → Type _
  | 0 => PUnit
  | n + 1 => A × Word A n

instance wordFintype (A : Type*) [Fintype A] : (n : ℕ) → Fintype (Word A n)
  | 0 => inferInstanceAs (Fintype PUnit)
  | n + 1 => by
    letI := wordFintype A n
    exact inferInstanceAs (Fintype (A × Word A n))

section Products

variable {A : Type*} [Fintype A] [DecidableEq A]

noncomputable def unitLaw : Law PUnit where
  mass _ := 1
  nonneg _ := by norm_num
  total := by simp

noncomputable def productLaw (π : Law A) : (n : ℕ) → Law (Word A n)
  | 0 => unitLaw
  | n + 1 => tensor π (productLaw π n)

noncomputable def productRows (K : A → Law A) : (n : ℕ) → Word A n → Law (Word A n)
  | 0, _ => unitLaw
  | n + 1, x => tensor (K x.1) (productRows K n x.2)

/-- The leaf law after `n` independent pipes of length `ell`, with an arbitrary joint
law for their heads. The heads need not be independent. -/
noncomputable def pipeObservation (π : Law A) (retention : ℝ) (hRetention : 0 ≤ retention) (hRetention' : retention ≤ 1)
    (n ell : ℕ) (w : Law (Word A n)) : Law (Word A n) :=
  mix w (productRows (chain π retention hRetention hRetention' ell) n)

end Products

def burst (j : ℕ) : ℕ := 16 ^ j
def totalBurst (j : ℕ) : ℕ := ∑ i ∈ Finset.range (j + 1), burst i
def endDepth (j : ℕ) : ℕ := 4 * totalBurst j
def pipeCount (j : ℕ) : ℕ := 16 ^ totalBurst j
def pipeLength (j : ℕ) : ℕ := 3 * burst j
def phaseDepth (s t : ℕ) : ℕ := 4 * s + t
def phaseExponent (s h t : ℕ) : ℕ := s + min t h

noncomputable def theta : ℝ := 3 / 5
noncomputable def ratio : ℝ := (16 : ℝ) ^ 16 * theta ^ 90
noncomputable def budget (j : ℕ) : ℝ :=
  (16 : ℝ) ^ totalBurst j * theta ^ (6 * burst j)

end BurstPipes
-- END SHARED DEFINITIONS

namespace BurstPipesChallenge

open BurstPipes Filter

variable {A : Type*} [Fintype A] [DecidableEq A]

theorem pipe_observations_tv_sq (π : Law A) (hπ : ∀ x, 0 < π.mass x)
    {retention : ℝ} (hRetention : 0 ≤ retention) (hRetention' : retention ≤ 1) (n ell : ℕ)
    (u v : Law (Word A n)) :
    tv (pipeObservation π retention hRetention hRetention' n ell u) (pipeObservation π retention hRetention hRetention' n ell v) ^ 2 ≤
      4 * n * stationaryCost π * retention ^ (2 * ell) := by
  sorry

theorem phase_level_bound (s h t : ℕ) (ht : t ≤ 4 * h) :
    2 ^ phaseDepth s t ≤ 16 ^ phaseExponent s h t := by
  sorry

theorem endpoint_level_identity (j : ℕ) : pipeCount j = 2 ^ endDepth j := by
  sorry

theorem budget_step (j : ℕ) : budget (j + 1) = budget j * ratio ^ burst j := by
  sorry

theorem stage_tv_bound (π : Law A) (hπ : ∀ x, 0 < π.mass x)
    {retention : ℝ} (hRetention : 0 ≤ retention) (hRetention' : retention ≤ 1) (hRetentionθ : retention ≤ theta) (j : ℕ)
    (u v : Law (Word A (pipeCount j))) :
    tv (pipeObservation π retention hRetention hRetention' (pipeCount j) (pipeLength j) u)
      (pipeObservation π retention hRetention hRetention' (pipeCount j) (pipeLength j) v) ^ 2 ≤
        4 * stationaryCost π * budget j := by
  sorry

theorem stage_tv_tendsto_zero (π : Law A) (hπ : ∀ x, 0 < π.mass x)
    {retention : ℝ} (hRetention : 0 ≤ retention) (hRetention' : retention ≤ 1) (hRetentionθ : retention ≤ theta)
    (u v : (j : ℕ) → Law (Word A (pipeCount j))) :
    Tendsto (fun j =>
      tv (pipeObservation π retention hRetention hRetention' (pipeCount j) (pipeLength j) (u j))
        (pipeObservation π retention hRetention hRetention' (pipeCount j) (pipeLength j) (v j)))
      atTop (nhds 0) := by
  sorry

end BurstPipesChallenge
