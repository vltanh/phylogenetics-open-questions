module

public import BalancedDeletion.Defs

@[expose] public section
namespace BalancedDeletion

variable {n : ℕ}

theorem card_le (S : State n) : S.card ≤ n := by
  simpa using S.card_le_univ

theorem deficit_insert (S : State n) (i : Fin n) (hi : i ∉ S) :
    n - (insert i S).card = n - S.card - 1 := by
  rw [Finset.card_insert_of_notMem hi]
  omega

theorem deficit_insert_lt (S : State n) (i : Fin n) (hi : i ∉ S) :
    n - (insert i S).card < n - S.card := by
  have h := card_le (insert i S)
  rw [Finset.card_insert_of_notMem hi] at h ⊢
  omega

theorem deficit_zero_iff (S : State n) : n - S.card = 0 ↔ S = Finset.univ := by
  constructor
  · intro h
    apply Finset.eq_univ_of_card
    have hc := card_le S
    simpa using (show S.card = n by omega)
  · intro h
    simp [h]

theorem unit_balanced : Balanced (unitRates n) := by
  intro S
  simp [outgoing, incoming, unitRates, Finset.card_compl]

theorem forward_scale (w : Rates n) (p : State n → ℝ) (a : ℝ) (S : State n) :
    forward w (fun T => a * p T) S = a * forward w p S := by
  simp only [forward]
  calc
    (∑ i ∈ Sᶜ, w (insert i S) i * (a * p (insert i S))) -
        outgoing w S * (a * p S) =
      (∑ i ∈ Sᶜ, a * (w (insert i S) i * p (insert i S))) -
        a * (outgoing w S * p S) := by
          congr 1
          · apply Finset.sum_congr rfl
            intro i hi
            ring
          · ring
    _ = a * forward w p S := by
      rw [← Finset.mul_sum]
      unfold forward
      ring

theorem forward_profile (w : Rates n) (c : ℝ) (S : State n) :
    forward w (profile n c) S =
      incoming w S * c ^ (n - S.card - 1) - outgoing w S * c ^ (n - S.card) := by
  unfold forward profile
  have hs : (∑ i ∈ Sᶜ, w (insert i S) i * c ^ (n - (insert i S).card)) =
      (∑ i ∈ Sᶜ, w (insert i S) i * c ^ (n - S.card - 1)) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [deficit_insert S i (Finset.mem_compl.mp hi)]
  rw [hs, ← Finset.sum_mul]
  rfl

/-- Only two positive profile probes are needed to certify all balance equations. -/
theorem balanced_iff_two_probes (w : Rates n) :
    Balanced w ↔ ∀ S,
      forward w (profile n 1) S = forward (unitRates n) (profile n 1) S ∧
      forward w (profile n 2) S = forward (unitRates n) (profile n 2) S := by
  constructor
  · intro h S
    constructor <;> rw [forward_profile, forward_profile,
      (h S).1, (h S).2, (unit_balanced S).1, (unit_balanced S).2]
  · intro h S
    obtain ⟨h1, h2⟩ := h S
    rw [forward_profile, forward_profile,
      (unit_balanced S).1, (unit_balanced S).2] at h1 h2
    simp only [one_pow, mul_one] at h1
    by_cases hz : n - S.card = 0
    · have hS : S = Finset.univ := (deficit_zero_iff S).mp hz
      have hi : incoming w S = 0 := by simp [incoming, hS]
      simp only [hz, Nat.cast_zero, zero_sub] at h1
      constructor
      · linarith
      · simpa [hz] using hi
    · have hp : (2 : ℝ) ^ (n - S.card) =
          2 * (2 : ℝ) ^ (n - S.card - 1) := by
        have hNat : n - S.card = (n - S.card - 1) + 1 := by omega
        conv_lhs => rw [hNat, pow_succ]
        ring
      rw [hp] at h2
      have heq : (incoming w S - 2 * outgoing w S -
          (((n - S.card : ℕ) : ℝ) - 2 * (S.card : ℝ))) *
          (2 : ℝ) ^ (n - S.card - 1) = 0 := by
        linear_combination h2
      have hnz : (2 : ℝ) ^ (n - S.card - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      have heq' := (mul_eq_zero.mp heq).resolve_right hnz
      constructor <;> linarith

theorem balanced_forward_profile (w : Rates n) (h : Balanced w) (c : ℝ)
    (S : State n) :
    forward w (profile n c) S = forward (unitRates n) (profile n c) S := by
  rw [forward_profile, forward_profile, (h S).1, (h S).2,
    (unit_balanced S).1, (unit_balanced S).2]

/-- Condition (ii) of Ezawa: every allowed deletion changes total exit rate by -1. -/
theorem exit_increment (w : Rates n) (h : Balanced w) (S : State n)
    (i : Fin n) (hi : i ∈ S) : outgoing w (S.erase i) - outgoing w S = -1 := by
  rw [(h (S.erase i)).1, (h S).1, Finset.card_erase_of_mem hi]
  have hp : 1 ≤ S.card := Finset.card_pos.mpr ⟨i, hi⟩
  rw [Nat.cast_sub hp]
  norm_num

theorem history_mass_formula (w : Rates n)
    (hin : ∀ S, incoming w S = ((n - S.card : ℕ) : ℝ)) :
    ∀ r S, historyMass w r S =
      if r = n - S.card then (Nat.factorial r : ℝ) else 0 := by
  intro r
  induction r with
  | zero =>
      intro S
      simp only [historyMass, Nat.factorial_zero, Nat.cast_one]
      have hz : (0 = n - S.card) ↔ S = Finset.univ := by
        simpa [eq_comm] using deficit_zero_iff S
      simp [hz]
  | succ r ih =>
      intro S
      by_cases he : r + 1 = n - S.card
      · have hs : historyMass w (r + 1) S =
            incoming w S * (Nat.factorial r : ℝ) := by
          unfold historyMass
          have hterm : ∀ i ∈ Sᶜ,
              historyMass w r (insert i S) = (Nat.factorial r : ℝ) := by
            intro i hi
            rw [ih]
            have hh := deficit_insert S i (Finset.mem_compl.mp hi)
            have hr : r = n - (insert i S).card := by omega
            simp [hr]
          calc
            (∑ i ∈ Sᶜ, w (insert i S) i * historyMass w r (insert i S)) =
                ∑ i ∈ Sᶜ, w (insert i S) i * (Nat.factorial r : ℝ) := by
                  apply Finset.sum_congr rfl
                  intro i hi
                  rw [hterm i hi]
            _ = incoming w S * (Nat.factorial r : ℝ) :=
              (Finset.sum_mul _ _ _).symm
        rw [hs, hin, ← he]
        simp [Nat.factorial_succ, Nat.cast_mul]
      · have hs : historyMass w (r + 1) S = 0 := by
          unfold historyMass
          apply Finset.sum_eq_zero
          intro i hi
          rw [ih]
          have hcard := card_le (insert i S)
          have hm := Finset.mem_compl.mp hi
          rw [Finset.card_insert_of_notMem hm] at hcard
          have hh := deficit_insert S i hm
          have hr : r ≠ n - (insert i S).card := by omega
          simp [hr]
        simp [hs, he]

end BalancedDeletion
