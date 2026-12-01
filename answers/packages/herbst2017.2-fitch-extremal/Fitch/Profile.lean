import Std

/-! Integer arithmetic of the piecewise linear lower bound. -/

namespace Fitch

/-- Numerator of the chord interpolant; its denominator is p. -/
def profile (p h : Nat) : Nat := 2 ^ (h / p) * (p + h % p)

theorem profile_zero (p : Nat) : profile p 0 = p := by simp [profile]

theorem profile_shift {p : Nat} (hp : 0 < p) (h : Nat) :
    profile p (h+p) = 2 * profile p h := by
  simp [profile, Nat.add_div_right _ hp, Nat.pow_succ, Nat.mul_left_comm, Nat.mul_comm,
    Nat.mul_assoc]

theorem profile_block {p : Nat} (hp : 0 < p) (k j : Nat) (hj : j ≤ p) :
    profile p (p*k+j) = 2^k * (p+j) := by
  induction k with
  | zero =>
    rcases Nat.lt_or_eq_of_le hj with h | rfl
    · simp [profile, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
    · simpa [Nat.two_mul, profile_zero] using profile_shift hp 0
  | succ k ih =>
    rw [show p*(k+1)+j = (p*k+j)+p by rw [Nat.mul_succ]; omega,
      profile_shift hp, ih, Nat.pow_succ]
    simp [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm]

theorem profile_step {p : Nat} (hp : 0 < p) (h : Nat) :
    profile p (h+1) = profile p h + 2^(h/p) := by
  have e := Nat.div_add_mod h p
  have b := Nat.mod_lt h hp
  calc
    profile p (h+1) = profile p (p*(h/p)+(h%p+1)) := congrArg _ (by omega)
    _ = 2^(h/p) * (p+(h%p+1)) := profile_block hp _ _ (by omega)
    _ = _ := by simp [profile, ← Nat.add_assoc, Nat.mul_succ]

theorem profile_mono {p : Nat} (hp : 0 < p) {x y : Nat} (h : x ≤ y) :
    profile p x ≤ profile p y := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [profile_step hp]; exact Nat.le_trans ih (Nat.le_add_right _ _)

private theorem spread {p : Nat} (hp : 0 < p) (x d g : Nat) :
    profile p (x+d) + profile p (x+g) ≤ profile p x + profile p (x+g+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, profile_step hp, ← Nat.add_assoc, profile_step hp]
    have e : 2^((x+d)/p) ≤ 2^((x+g+d)/p) :=
      Nat.pow_le_pow_right (by decide) ((Nat.le_div_iff_mul_le hp).2 (by
        have e := Nat.div_add_mod (x+d) p
        rw [Nat.mul_comm]; omega))
    omega

theorem profile_midpoint {p : Nat} (hp : 0 < p) {x y m : Nat} (h : 2*m ≤ x+y) :
    2*profile p m ≤ profile p x + profile p y := by
  suffices aux : ∀ a b : Nat, a ≤ b → 2*m ≤ a+b →
      2*profile p m ≤ profile p a + profile p b by
    rcases Nat.le_total x y with hxy | hyx
    · exact aux x y hxy h
    · simpa [Nat.add_comm] using aux y x hyx (by omega)
  intro a b hab hm
  by_cases ha : m ≤ a
  · have := profile_mono hp ha
    have := profile_mono hp (Nat.le_trans ha hab)
    omega
  · have hs := spread hp a (m-a) (m-a)
    rw [show a+(m-a)=m by omega] at hs
    have := profile_mono hp (show m+(m-a) ≤ b by omega)
    omega

/-- Split at two points of one affine piece. One endpoint has integral height
in units of p and therefore integral *cost* after dividing by p. -/
theorem profile_split {p h : Nat} (hp : 2 ≤ p) (hh : p < h) :
    ∃ x y m : Nat, x < h ∧ y < h ∧ x+y = 2*(h-p) ∧
      profile p x = p*m ∧ profile p x + profile p y = profile p h := by
  let z := h-p
  let k := z/p
  let j := z%p
  have hp0 : 0 < p := by omega
  have hj : j < p := Nat.mod_lt _ hp0
  have hz : p*k+j = z := Nat.div_add_mod z p
  have hh' : p*k+j+p = h := by dsimp [z] at hz; omega
  have H : profile p h = 2*(2^k * (p+j)) := by
    rw [← hh', profile_shift hp0, profile_block hp0 _ _ (by omega)]
  by_cases low : 2*j ≤ p
  · refine ⟨p*k, p*k+2*j, 2^k, by omega, by omega, by omega, ?_, ?_⟩
    · simpa [Nat.mul_comm] using profile_block hp0 k 0 (by omega)
    · have hx := profile_block hp0 k 0 (by omega)
      simp only [Nat.add_zero] at hx
      rw [hx, profile_block hp0 _ _ low, H]
      simp [Nat.two_mul, Nat.mul_add] <;> omega
  · refine ⟨p*k+p, p*k+(2*j-p), 2^k*2, by omega, by omega, by omega, ?_, ?_⟩
    · rw [profile_block hp0 _ _ (Nat.le_refl _)]
      rw [Nat.mul_two, Nat.mul_add, Nat.mul_add, Nat.mul_comm (2^k) p]
    · rw [profile_block hp0 _ _ (Nat.le_refl _), profile_block hp0 _ _ (by omega), H,
        show p+(2*j-p)=j+j by omega]
      simp [Nat.two_mul, Nat.mul_add] <;> omega

end Fitch
