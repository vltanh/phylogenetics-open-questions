import SBDSpan.Defs

noncomputable section
open scoped BigOperators
namespace SBDSpan
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Every coordinate of a positive normalized vector is at most one. -/
theorem prob_le_one (π : κ → ℝ) (hπ : ∀ a, 0 < π a) (hs : ∑ a, π a = 1)
    (a : κ) : π a ≤ 1 := by
  rw [← hs]
  exact Finset.single_le_sum (fun b _ => (hπ b).le) (Finset.mem_univ a)

/-- A uniform, explicit positive perturbation radius. -/
def radius (π : κ → ℝ) : ℝ := (∏ a, π a) / 2

theorem radius_pos (π : κ → ℝ) (hπ : ∀ a, 0 < π a) : 0 < radius π := by
  exact div_pos (Finset.prod_pos fun a _ => hπ a) (by norm_num)

theorem radius_le (π : κ → ℝ) (hπ : ∀ a, 0 < π a) (hs : ∑ a, π a = 1)
    (a : κ) : radius π ≤ π a / 2 := by
  have h : (∏ b, π b) ≤ π a := by
    simpa using Finset.prod_le_prod_of_subset_of_le_one₀
      (show ({a} : Finset κ) ⊆ Finset.univ by simp)
      (fun b _ => (hπ b).le)
      (fun b _ _ => prob_le_one π hπ hs b)
  exact div_le_div_of_nonneg_right h (by norm_num)

/-- Centering an indicator gives a bounded vector of mean zero. -/
def rootContrast (π : κ → ℝ) (a : κ) (r : κ) : ℝ :=
  (if r = a then 1 else 0) - π a

theorem rootContrast_mean (π : κ → ℝ) (hs : ∑ r, π r = 1) (a : κ) :
    ∑ r, π r * rootContrast π a r = 0 := by
  simp [rootContrast, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs]

theorem rootContrast_abs (π : κ → ℝ) (hπ : ∀ a, 0 < π a)
    (hs : ∑ a, π a = 1) (a r : κ) : |rootContrast π a r| ≤ 1 := by
  have h0 := (hπ a).le
  have h1 := prob_le_one π hπ hs a
  rw [rootContrast]
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

theorem coordinateContrast_sum (π : κ → ℝ) (hs : ∑ a, π a = 1) (x : κ) :
    (∑ a, ((if x = a then 1 else 0) - π a)) = 0 := by
  simp [Finset.sum_sub_distrib, hs]

theorem coordinateContrast_abs (π : κ → ℝ) (hπ : ∀ a, 0 < π a)
    (hs : ∑ a, π a = 1) (x a : κ) : |(if x = a then (1 : ℝ) else 0) - π a| ≤ 1 := by
  have h0 := (hπ a).le
  have h1 := prob_le_one π hπ hs a
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

/-- All finite-difference witnesses are genuine positive stationary Markov kernels. -/
theorem perturb_good (π u : κ → ℝ) (v : ι → κ → ℝ)
    (hπ : ∀ a, 0 < π a) (hs : ∑ a, π a = 1)
    (hu : ∑ r, π r * u r = 0) (hv : ∀ i, ∑ a, v i a = 0)
    (hub : ∀ r, |u r| ≤ 1) (hvb : ∀ i a, |v i a| ≤ 1) (S : Finset ι) :
    PositiveStationary π (perturb π u v (radius π) S) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i r a
    by_cases hi : i ∈ S
    · have he := radius_pos π hπ
      have ha := radius_le π hπ hs a
      have hab : |radius π * u r * v i a| ≤ radius π := by
        rw [abs_mul, abs_mul, abs_of_pos he]
        calc
          radius π * |u r| * |v i a| ≤ radius π * 1 * 1 := by
            gcongr
            · exact hub r
            · exact hvb i a
          _ = radius π := by ring
      have hlo := (abs_le.mp hab).1
      simp only [perturb, if_pos hi]
      linarith [hπ a]
    · simpa [perturb, hi] using hπ a
  · intro i r
    by_cases hi : i ∈ S
    · simp [perturb, hi, Finset.sum_add_distrib, ← Finset.mul_sum, hs, hv i]
    · simp [perturb, hi, hs]
  · intro i a
    by_cases hi : i ∈ S
    · simp only [perturb, if_pos hi, mul_add, Finset.sum_add_distrib]
      have hx : (∑ r, π r * (radius π * u r * v i a)) =
          radius π * (∑ r, π r * u r) * v i a := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r _
        ring
      rw [hx, hu]
      simp [← Finset.sum_mul, hs]
    · simp [perturb, hi, ← Finset.sum_mul, hs]

/-- Closed formula for every moment of a centered single-state indicator. -/
theorem rootContrast_moment (π : κ → ℝ) (hs : ∑ r, π r = 1) (a : κ) (j : ℕ) :
    moment π (rootContrast π a) j =
      π a * (1 - π a) ^ j + (1 - π a) * (-π a) ^ j := by
  have hsum : (∑ r ∈ (Finset.univ : Finset κ).erase a, π r) = 1 - π a := by
    have h := Finset.add_sum_erase (Finset.univ : Finset κ) π (Finset.mem_univ a)
    rw [hs] at h
    linarith
  rw [moment, ← Finset.add_sum_erase (Finset.univ : Finset κ)
    (fun r => π r * rootContrast π a r ^ j) (Finset.mem_univ a)]
  simp only [rootContrast, ↓reduceIte, one_mul]
  have he : (∑ r ∈ (Finset.univ : Finset κ).erase a,
      π r * ((if r = a then (1 : ℝ) else 0) - π a) ^ j) =
      (1 - π a) * (-π a) ^ j := by
    calc
      _ = ∑ r ∈ (Finset.univ : Finset κ).erase a, π r * (-π a) ^ j := by
        apply Finset.sum_congr rfl
        intro r hr
        simp [Finset.ne_of_mem_erase hr]
      _ = _ := by rw [← Finset.sum_mul, hsum]
  rw [he]

/-- A rare root state makes every interaction order at least two observable. -/
theorem rootContrast_moment_pos (π : κ → ℝ) (hs : ∑ r, π r = 1)
    (a : κ) (ha0 : 0 < π a) (ha : π a < 1 / 2) (j : ℕ) (hj : 2 ≤ j) :
    0 < moment π (rootContrast π a) j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
  have hq : 0 < 1 - π a := by linarith
  have hpq : π a < 1 - π a := by linarith
  have hpow : (π a) ^ (m + 1) < (1 - π a) ^ (m + 1) :=
    pow_lt_pow_left₀ hpq ha0.le (by omega)
  have hlo : -(π a) ^ (2 + m) ≤ (-π a) ^ (2 + m) := by
    simpa [abs_pow, abs_neg, abs_of_pos ha0] using neg_abs_le ((-π a) ^ (2 + m))
  have hstrict : 0 < π a * (1 - π a) *
      ((1 - π a) ^ (m + 1) - (π a) ^ (m + 1)) :=
    mul_pos (mul_pos ha0 hq) (sub_pos.mpr hpow)
  rw [rootContrast_moment π hs]
  have hfac : π a * (1 - π a) ^ (2 + m) -
      (1 - π a) * (π a) ^ (2 + m) =
      π a * (1 - π a) * ((1 - π a) ^ (m + 1) - (π a) ^ (m + 1)) := by
    rw [show 2 + m = (m + 1) + 1 by omega, pow_succ, pow_succ]
    ring
  nlinarith [mul_le_mul_of_nonneg_left hlo hq.le]

end SBDSpan
