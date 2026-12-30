module

public import RareDiscordance.ClockDefs

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace RareDiscordance


variable {X : Type*} [Fintype X] {q : X → X → ℕ} {p : X → ℝ} {L i : ℕ}

/-- `lem:layers` Merging a pair lowers the number of available pairs. -/
theorem kingman_falls (j : ℕ) (hj : 0 < j) :
    j.choose 2 < (j + 1).choose 2 := by
  rw [Nat.choose_succ_succ' j 1, Nat.choose_one_right]
  exact Nat.lt_add_of_pos_left hj

lemma incoming_zero (hq : Falling q) (hp : Within q i p) (z : X) (hz : i ≤ risk q z) :
    incoming q p z = 0 := by
  refine Finset.sum_eq_zero fun x _ => ?_
  rcases (q x z).eq_zero_or_pos with h | h
  · simp [h]
  · rw [hp.2 x (hz.trans_lt (hq x z h)), zero_mul]

lemma step_support (hq : Falling q) (hp : Within q i p) (hi : 0 < i) :
    Within q (i - 1) (clockStep q i p) := by
  have hi' : 0 < (i : ℝ) := by positivity
  refine ⟨⟨fun z => ?_, ?_⟩, fun z hz => ?_⟩
  · refine add_nonneg ?_ (div_nonneg (Finset.sum_nonneg fun x _ =>
      mul_nonneg (hp.1.1 x) (Nat.cast_nonneg _)) hi'.le)
    by_cases hz : i < risk q z
    · simp [hp.2 _ hz]
    · exact mul_nonneg (hp.1.1 _) (sub_nonneg.mpr
        ((div_le_one hi').mpr (by exact_mod_cast le_of_not_gt hz)))
  · have hm : ∑ z, incoming q p z = ∑ z, p z * risk q z := by
      unfold incoming risk
      rw [Finset.sum_comm]
      simp [Finset.mul_sum]
    simp only [clockStep, mul_sub, mul_one, ← mul_div_assoc, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.sum_div, hm, hp.1.2, sub_add_cancel]
  · have hz' : i ≤ risk q z := by omega
    rw [clockStep, incoming_zero hq hp z hz', zero_div, add_zero]
    rcases hz'.eq_or_lt with h | h
    · rw [← h, div_self hi'.ne', sub_self, mul_zero]
    · rw [hp.2 _ h, zero_mul]

/-- `lem:layers` Each layer is a law supported on the remaining rate budget. -/
theorem layer_law (hq : Falling q) (hp : Within q L p) (k : ℕ) (hk : k ≤ L) :
    Within q (L - k) (layers q p L k) := by
  induction k with
  | zero => simpa [layers] using hp
  | succ k ih =>
    rw [layers, ← Nat.sub_sub]
    exact step_support hq (ih (by omega)) (by omega)

/-- `lem:layers` The Bernstein branch kernel preserves mass and positivity. -/
theorem branch_law (hq : Falling q) (hp : Within q L p) (x : ℝ) (hx : 0 ≤ x ∧ x ≤ 1) :
    ProbabilityVector (propagateBranch q p L x) := by
  constructor
  · intro z
    refine Finset.sum_nonneg fun k hk => mul_nonneg ?_ ((layer_law hq hp k
      (Nat.le_of_lt_succ (Finset.mem_range.mp hk))).1.1 z)
    exact mul_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.mpr hx.2) _) (pow_nonneg hx.1 _))
      (Nat.cast_nonneg _)
  · unfold propagateBranch
    rw [Finset.sum_comm]
    calc
      _ = ∑ k ∈ Finset.range (L + 1), bernstein L k x := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [← Finset.mul_sum, (layer_law hq hp k
          (Nat.le_of_lt_succ (Finset.mem_range.mp hk))).1.2, mul_one]
      _ = 1 := by rw [show (∑ k ∈ Finset.range (L + 1), bernstein L k x) =
        ((1 - x) + x) ^ L from (add_pow _ _ _).symm, sub_add_cancel, one_pow]

/-- `lem:layers` The endpoints select the initial and terminal layers. -/
theorem branch_endpoints (q : X → X → ℕ) (p : X → ℝ) (L : ℕ) :
    propagateBranch q p L 1 = p ∧ propagateBranch q p L 0 = layers q p L L := by
  constructor
  · funext z
    rw [propagateBranch, Finset.sum_range_succ']
    simp [bernstein, layers]
  · funext z
    rw [propagateBranch, Finset.sum_range_succ]
    have hz (i) (hi : i ∈ Finset.range L) :
        bernstein L i 0 * layers q p L i z = 0 := by
      simp [bernstein, zero_pow (Nat.sub_pos_of_lt (Finset.mem_range.mp hi)).ne']
    rw [Finset.sum_eq_zero hz]
    simp [bernstein]

lemma layer_forward (hq : Falling q) (hp : Within q L p) (k : ℕ) (hk : k ≤ L) (z : X) :
    forward q (layers q p L k) z =
      ↑(L - k : ℕ) * (layers q p L (k + 1) z - layers q p L k z) := by
  have hh := layer_law hq hp k hk
  rw [forward, layers, clockStep]
  rcases hk.eq_or_lt with h | h
  · subst k
    rw [Nat.sub_self] at hh ⊢
    rw [incoming_zero hq hh z (Nat.zero_le _)]
    rcases (risk q z).eq_zero_or_pos with hh' | hh'
    · simp [hh']
    · simp [hh.2 z hh']
  · have hi : 0 < ((L - k : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt h
    field_simp
    ring

end RareDiscordance
