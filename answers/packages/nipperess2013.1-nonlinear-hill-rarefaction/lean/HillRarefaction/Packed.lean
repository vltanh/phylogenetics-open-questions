module

public import HillRarefaction.Main
public import HillRarefaction.PackedDefs

@[expose] public section

namespace HillRarefaction

open scoped BigOperators

/-- Every descendant count is bounded by the sample size, irrespective of the clock. -/
theorem score_le_total_length (t : Tree ℕ) :
    ∀ s : Finset (Obs t), score t s ≤ totalLength t * s.card ^ 2 := by
  induction t with
  | leaf n l => intro s; exact le_rfl
  | node l a b ia ib =>
      intro s
      have ha := ia s.toLeft
      have hb := ib s.toRight
      have hca := Finset.card_toLeft_le (u := s)
      have hcb := Finset.card_toRight_le (u := s)
      have hsa := Nat.pow_le_pow_left hca 2
      have hsb := Nat.pow_le_pow_left hcb 2
      have ha' := ha.trans (Nat.mul_le_mul_left (totalLength a) hsa)
      have hb' := hb.trans (Nat.mul_le_mul_left (totalLength b) hsb)
      simp only [score, totalLength]
      rw [Nat.add_mul, Nat.add_mul]
      exact Nat.add_le_add (Nat.add_le_add (le_refl _) ha') hb'

/-- Positive root-to-observation distances imply a positive sampled total depth. -/
theorem positive_mass (t : Tree ℕ) : PositivePaths t →
    ∀ s : Finset (Obs t), 0 < s.card → 0 < mass t s := by
  induction t with
  | leaf n l =>
      intro hp s hs
      rcases hp with hn | hl
      · have hcard : s.card ≤ n := by
          change s.card ≤ population (Tree.leaf n l)
          rw [← card_obs (Tree.leaf n l)]
          exact Finset.card_le_univ s
        omega
      · exact Nat.mul_pos hl hs
  | node l a b ia ib =>
      intro hp s hs
      rcases hp with hl | ⟨ha, hb⟩
      · have h := Nat.mul_pos hl hs
        simp only [mass]
        omega
      · have hc := Finset.card_toLeft_add_card_toRight (u := s)
        by_cases hleft : 0 < s.toLeft.card
        · have h := ia ha s.toLeft hleft
          simp only [mass]
          omega
        · have hzero : s.toLeft.card = 0 := Nat.eq_zero_of_not_pos hleft
          have hsplit : s.toLeft.card + s.toRight.card = s.card := hc
          rw [hzero, zero_add] at hsplit
          have hright : 0 < s.toRight.card := hsplit.symm ▸ hs
          have h := ib hb s.toRight hright
          simp only [mass]
          omega

/-- The nonclock denominator is positive on every nonempty legitimate sample. -/
theorem positive_score (t : Tree ℕ) (hp : PositivePaths t)
    (s : Finset (Obs t)) (hs : 0 < s.card) : 0 < score t s :=
  lt_of_lt_of_le (positive_mass t hp s hs) (mass_le_score t s)

/-- The packed edge contributions add to the desired pair of statistics. -/
theorem packed_energy (B : ℕ) (t : Tree ℕ) :
    ∀ s : Finset (Obs t),
      natEnergy (fun l k => l * (B * k + k ^ 2)) t s = packedScore B t s := by
  induction t with
  | leaf n l => intro s; simp only [natEnergy, packedScore, mass, score]; ring
  | node l a b ia ib =>
      intro s
      simp only [natEnergy]
      rw [ia, ib]
      simp only [packedScore, mass, score]
      ring

/-- The packed histogram is still the exact count of actual labelled subsets. -/
theorem packed_response_exact (B : ℕ) (t : Tree ℕ) (m : ℕ) (g : ℕ → ℝ) :
    histogramMap g (packedTable B t m) / (population t).choose m =
      expectation t m (fun s => g (packedScore B t s)) := by
  unfold packedTable
  rw [nat_response_exact]
  congr 1
  funext s
  rw [packed_energy]

/-- Quotient and remainder recover both statistics without loss. -/
theorem packed_digits (B : ℕ) (t : Tree ℕ) (s : Finset (Obs t))
    (hsmall : score t s < B) :
    packedScore B t s / B = mass t s ∧ packedScore B t s % B = score t s := by
  have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) hsmall
  constructor
  · rw [packedScore, Nat.add_comm, Nat.add_mul_div_left _ _ hB]
    simp only [Nat.div_eq_of_lt hsmall, zero_add]
  · rw [packedScore, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsmall]

/-- A single base works for all size-m subsets. -/
theorem score_lt_packed_base (t : Tree ℕ) (m : ℕ)
    (s : Finset (Obs t)) (hs : s.card = m) : score t s < packedBase t m := by
  have h := score_le_total_length t s
  rw [hs] at h
  unfold packedBase
  omega

/-- Exact mean and every integer raw moment on all rooted rational-length trees
whose sampled root-to-tip depths are positive; no ultrametric assumption is used. -/
theorem hill_two_general_moment_exact (t : Tree ℕ) (m r : ℕ) :
    hillTwoGeneralMoment t m r =
      expectation t m (fun s => hillTwoGeneral t m s ^ r) := by
  unfold hillTwoGeneralMoment
  rw [packed_response_exact]
  unfold expectation
  congr 1
  apply Finset.sum_congr rfl
  intro s hs
  by_cases hsm : s.card = m
  · rw [if_pos hsm, if_pos hsm]
    obtain ⟨hdiv, hmod⟩ := packed_digits (packedBase t m) t s
      (score_lt_packed_base t m s hsm)
    dsimp only
    rw [hdiv, hmod]
    rfl
  · simp only [if_neg hsm]

/-- Exact variance of the sample-normalized order-two diversity. -/
theorem hill_two_general_variance_exact (t : Tree ℕ) (m : ℕ) :
    variance t m (hillTwoGeneral t m) =
      hillTwoGeneralMoment t m 2 - (hillTwoGeneralMoment t m 1) ^ 2 := by
  rw [hill_two_general_moment_exact, hill_two_general_moment_exact]
  simp [variance]

/-- The arithmetic definition is exactly mean depth divided by collision sum. -/
theorem nonclock_hill_two_formula (t : Tree ℕ) (m : ℕ) (hm : 0 < m)
    (s : Finset (Obs t)) (hq : 0 < score t s) :
    ((mass t s : ℝ) / m) / ((score t s : ℝ) / (m : ℝ) ^ 2) =
      hillTwoGeneral t m s := by
  have hm' : (m : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hm)
  have hq' : (score t s : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hq)
  unfold hillTwoGeneral
  field_simp [hm', hq'] <;> ring

/-- The order-two mean diversity remains between one and the sample size. -/
theorem hill_two_general_bounds (t : Tree ℕ) (hp : PositivePaths t)
    (m : ℕ) (hm : 0 < m) (s : Finset (Obs t)) (hs : s.card = m) :
    1 ≤ hillTwoGeneral t m s ∧ hillTwoGeneral t m s ≤ m := by
  have hpos : 0 < score t s := positive_score t hp s (by omega)
  have hpos' : (0 : ℝ) < score t s := Nat.cast_pos.mpr hpos
  have hupper := score_le_card_mass t s
  rw [hs] at hupper
  have hupper' : (score t s : ℝ) ≤ (m : ℝ) * mass t s := by exact_mod_cast hupper
  have hlower' : (mass t s : ℝ) ≤ score t s := by exact_mod_cast mass_le_score t s
  have hmul := mul_le_mul_of_nonneg_left hlower' (show (0 : ℝ) ≤ m by positivity)
  unfold hillTwoGeneral
  constructor
  · apply (le_div_iff₀ hpos').2
    simpa only [one_mul] using hupper'
  · exact (div_le_iff₀ hpos').2 hmul

/-- The general definition reduces to the fixed-height one on a clock tree. -/
theorem general_eq_clock (t : Tree ℕ) (H m : ℕ) (hc : Clock t H)
    (s : Finset (Obs t)) (hs : s.card = m) :
    hillTwoGeneral t m s = hillTwo t H m s := by
  have hmass := clock_mass t H hc s
  rw [hs] at hmass
  simp only [hillTwoGeneral, hillTwo, hmass, Nat.cast_mul]
  ring

end HillRarefaction
