module
public import BOne.Population

public noncomputable section
open scoped BigOperators
open Finset Finset.HasAntidiagonal
namespace BOne

theorem yule_mean_at_split (m : ℕ) :
    mean .yule (m+2) = (2 : ℚ)/(m+1 : ℕ) *
      ∑ i ∈ range (m+1), (avg .yule (i+1) full) := by
  change weightedSum .yule (m+2) proper / mass .yule (m+2) = _
  rw [proper_sum_split, mass_yule (m+1)]
  have he : ∀ p ∈ antidiagonal m,
      (mult .yule (m+2) (p.1+1) : ℚ) *
         (weightedSum .yule (p.1+1) full * mass .yule (p.2+1) +
           mass .yule (p.1+1) * weightedSum .yule (p.2+1) full) =
      m.factorial * (avg .yule (p.1+1) full + avg .yule (p.2+1) full) := by
    intro p hp
    have h := mem_antidiagonal.mp hp
    rw [sum_eq_mass_mul_avg _ _ (by omega), sum_eq_mass_mul_avg _ _ (by omega)]
    rw [mass_yule p.1, mass_yule p.2, ← yule_split_mass m p.1 p.2 h]
    ring
  rw [sum_congr rfl he, ← mul_sum, sum_add_distrib]
  have hswap : (∑ p ∈ antidiagonal m, avg .yule (p.2+1) full) =
      ∑ p ∈ antidiagonal m, avg .yule (p.1+1) full :=
    Nat.sum_antidiagonal_swap (f := fun p => avg .yule (p.1+1) full)
  rw [hswap, Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.factorial_succ]
  push_cast
  have hF : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero m)
  have hM : (m : ℚ) + 1 ≠ 0 := by positivity
  field_simp
  ring

private theorem yule_mean_step (m : ℕ) :
    (m+2 : ℕ) * mean .yule (m+3) =
      (m+3 : ℕ) * mean .yule (m+2) + 2 * tau .yule (m+2) := by
  have ha := yule_mean_at_split m
  have hb := yule_mean_at_split (m+1)
  rw [sum_range_succ, full_avg] at hb
  have h₁ : (m+1 : ℕ) * mean .yule (m+2) =
      2 * ∑ i ∈ range (m+1), avg .yule (i+1) full := by
    rw [ha]
    have hn : ((m+1 : ℕ) : ℚ) ≠ 0 := by positivity
    field_simp
  have h₂ : (m+2 : ℕ) * mean .yule (m+3) =
      2 * ((∑ i ∈ range (m+1), avg .yule (i+1) full) +
        (mean .yule (m+2) + tau .yule (m+2))) := by
    rw [show m+3 = m+1+2 by omega, hb]
    norm_num
    have hn : ((m+2 : ℕ) : ℚ) ≠ 0 := by positivity
    field_simp
    ring
  push_cast at h₁ h₂ ⊢
  linarith

theorem yule_mean_normalized (n : ℕ) (hn : 2 ≤ n) :
    mean .yule n / n = ∑ k ∈ Ico 2 n, limitMass .yule k * tau .yule k := by
  induction n, hn using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    rw [sum_Ico_succ_top hn, ← ih]
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
    have hstep := yule_mean_step m
    have hm2 : (m : ℚ)+2 ≠ 0 := by positivity
    have hm3 : (m : ℚ)+3 ≠ 0 := by positivity
    have i₂ : 2+m = m+2 := by omega
    have i₃ : 2+m+1 = m+3 := by omega
    rw [i₃, i₂]
    simp only [limitMass]
    push_cast at hstep ⊢
    calc
      _ = (((m : ℚ)+2) * mean .yule (m+3)) / ((m+2)*(m+3)) := by
        field_simp
      _ = (((m : ℚ)+3) * mean .yule (m+2) + 2*tau .yule (m+2)) /
          ((m+2)*(m+3)) := by rw [hstep]
      _ = _ := by field_simp; ring

theorem fringe_mean_yule (n : ℕ) (hn : 0 < n) :
    mean .yule n = ∑ k ∈ Ico 2 n, fringeCount .yule n k * tau .yule k := by
  rcases eq_or_lt_of_le (show 1 ≤ n by omega) with rfl | h
  · simp [mean_one]
  have hnq : (n : ℚ) ≠ 0 := by positivity
  have hd := yule_mean_normalized n (by omega)
  calc
    mean .yule n = (n : ℚ) * (mean .yule n / n) := by field_simp
    _ = _ := by
      rw [hd, mul_sum]
      apply sum_congr rfl
      intro k _
      simp [limitMass, fringeCount]
      ring

end BOne
