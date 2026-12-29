module

public import FullTripletDP.Chain

@[expose] public section

namespace FullTripletDP

private theorem ordered_pairs (a b : ℕ) (h : b ≤ a) : choose2 b ≤ choose2 a := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [choose2_add]
  omega

private theorem sink_cost (a b d : ℕ) (ha : b ≤ a) (hd : d < b) :
    d * choose2 b ≤ b * choose2 d + (b - d) * choose2 a := by
  have hc : b * d ≤ 2 * choose2 a := by
    have h := Nat.mul_le_mul_left b (by omega : d + 1 ≤ b)
    rw [Nat.mul_add, Nat.mul_one, ← (pair_scale b).2] at h
    have := ordered_pairs a b ha
    omega
  have eq : 2 * (d * choose2 b) + d * (b * d) =
      2 * (b * choose2 d) + b * (b * d) := by
    nlinarith only [congrArg (fun x => d * x) (pair_scale b).2,
      congrArg (fun x => b * x) (pair_scale d).2]
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hd.le
  rw [Nat.add_sub_cancel_left]
  nlinarith only [eq, Nat.mul_le_mul_left t hc]

theorem d_swap (a b c d : ℕ) (ha : b ≤ a) (hd : d < b) :
    dLink a b c d ≤ link a d c b := by
  have hs := sink_cost a b d ha hd
  have hc : choose2 b ≤ a * b := by
    have := Nat.mul_le_mul_right b ha
    have := (pair_scale b).2
    omega
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hd.le
  rw [Nat.add_sub_cancel_left] at hs
  unfold link dLink
  rw [choose2_add (a + (d + t)) c, choose2_add (a + d) c, choose2_add a (d + t),
    choose2_add a d]
  nlinarith only [hs, Nat.mul_le_mul_left c hc, Nat.zero_le (t * choose2 c)]

theorem d_keep (a b c d : ℕ) (ha : b ≤ a) (hd : b ≤ d) :
    dLink a b c d ≤ link a b c d := by
  have hc : choose2 b ≤ d * a := by
    have := Nat.mul_le_mul hd ha
    have := (pair_scale b).2
    omega
  unfold link dLink
  rw [choose2_add a b]
  nlinarith only [Nat.mul_le_mul_left c hc]

private theorem d_ordered (a b c d : ℕ) (ha : b ≤ a) (h : 0 < a + b + c) (pos : 0 < d) :
    dLink a b c d + best d ≤ best (a + b + c + d) := by
  rcases le_or_gt b d with hd | hd
  · exact (Nat.add_le_add_right (d_keep a b c d ha hd) _).trans (best_upper _ _ _ _ h pos)
  · rw [show a + b + c + d = a + d + c + b by omega]
    exact (Nat.add_le_add (d_swap a b c d ha hd) (best_mono hd.le)).trans
      (best_upper _ _ _ _ (by omega) (by omega))

theorem frame_upper (m : Bool) (a b c d : ℕ) (spread : 0 < a + b + c) (pos : 0 < d) :
    rim m a b c d + best d ≤ best (a + b + c + d) := by
  cases m
  · exact best_upper _ _ _ _ spread pos
  · change dLink a b c d + best d ≤ _
    rcases le_total a b with h | h
    · simpa [dLink, Nat.add_comm b a, Nat.mul_comm b a] using
        d_ordered b a c d h (by omega) pos
    · exact d_ordered a b c d h spread pos

end FullTripletDP
