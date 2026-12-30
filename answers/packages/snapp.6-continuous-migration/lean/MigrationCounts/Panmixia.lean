module

public import MigrationCounts.PanmixiaDefs
public import MigrationCounts.Routing
public import MigrationCounts.Root

@[expose] public noncomputable section

namespace MigrationCounts
open Finset

variable {D : Type*} [Fintype D] [DecidableEq D]
variable {R : Rates D} {n : ℕ} (C : Clock R n)

theorem rising_next (a c : ℝ) (k : ℕ) :
    rising a c (k+1) = rising a c k * (a + c / 2 * k) := by
  exact prod_range_succ _ _

omit [Fintype D] in
theorem beta_next (R : Rates D) (x : Counts D) (i : Tag D) :
    betaRow R (gain x i) i.1 =
    betaRow R x i.1 * (release R (gain x i) i /
      (release R (gain x i) i + killed R (gain x i) i)) := by
  rcases i with ⟨d,b⟩
  have h₁ : x (d,false) + 1 + x (d,true) = (x (d,false) + x (d,true)) + 1 := by omega
  have h₂ : x (d,false) + (x (d,true) + 1) = (x (d,false) + x (d,true)) + 1 := by omega
  cases b <;> simp [betaRow, gain, release, killed, other, h₁, h₂, rising_next,
    div_eq_mul_inv] <;> ring

theorem isolated_next (R : Rates D) (x : Counts D) (i : Tag D) :
    isolated R (gain x i) =
    isolated R x * (release R (gain x i) i /
      (release R (gain x i) i + killed R (gain x i) i)) := by
  rw [isolated, isolated, ← prod_erase_mul _ _ (mem_univ i.1),
    ← prod_erase_mul _ (betaRow R x) (mem_univ i.1), beta_next, mul_assoc]
  congr 1
  apply prod_congr rfl
  intro d hd
  have he := (mem_erase.mp hd).1
  rcases i with ⟨j,b⟩
  change d ≠ j at he
  simp [betaRow, gain, he]

omit [DecidableEq D] in
theorem isolated_empty (R : Rates D) (x : Counts D) (hx : size x = 0) :
    isolated R x = 1 := by
  simp [isolated, betaRow, zero_counts x hx, rising]

theorem isolated_boundary (R : Rates D) (n : ℕ) : Boundary n (isolated R) := by
  refine ⟨?_, isolated_empty R⟩
  intro x _
  rw [← tally_items x]
  induction items x with
  | nil =>
    rw [isolated_empty _ _ (by simp [size, tally])]
    norm_num
  | cons i xs ih =>
    rw [tally_cons, isolated_next]
    have hr := release_nn R (gain (tally xs) i) i
    have hk := killed_nn R (gain (tally xs) i) i
    have h₀ := add_nonneg hr hk
    refine ⟨mul_nonneg ih.1 (div_nonneg hr h₀), ?_⟩
    apply le_trans _ ih.2
    apply mul_le_of_le_one_right ih.1
    rcases h₀.eq_or_lt with h | h
    · rw [← h, div_zero]
      norm_num
    · exact (div_le_one h).mpr (le_add_of_nonneg_right hk)

theorem isolated_root {ρ : ℝ} (hr : FloorRate R ρ) (hc : ρ ≤ C.rate)
    (hj : ∀ d j, R.jump d j = 0) (x : Counts D) (hx : size x ≤ n) :
    stationary R C.rate x = isolated R x := by
  symm
  apply root_unique C (unit_weights R ρ hr) hc _ (isolated_boundary R n) _ x hx
  intro y _
  apply sum_eq_zero
  intro i _
  rcases Nat.eq_zero_or_pos (y i) with hi | hi
  · simp [hi]
  have he : gain (lose y i) i = y := by
    funext j
    by_cases h : j = i <;> simp [gain, lose, h, Nat.sub_add_cancel hi]
  have h := isolated_next R (lose y i) i
  rw [he] at h
  have hp : 0 < release R y i + killed R y i := by
    have hn := R.coal_nn i.1
    have h₁ : R.reset i ≤ release R y i := le_add_of_nonneg_right (by positivity)
    have h₂ : R.reset (other i) ≤ killed R y i := le_add_of_nonneg_right (by positivity)
    exact hr.1.trans_le ((hr.2 i).trans (add_le_add h₁ h₂))
  simp only [rowGenerator, proposals, rowRate, hj, zero_mul, sum_const_zero, add_zero, h]
  field_simp
  ring

end MigrationCounts
