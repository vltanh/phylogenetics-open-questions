module

public import FullTripletDP.SweepDefs
public import FullTripletDP.Chain

@[expose] public section

namespace FullTripletDP

private theorem quadratic (a q c : ℕ) (h : c ≤ q) :
    2 * (c * (choose2 a + a * (q - c))) + a * c * (1 + 2 * c) =
      a * c * (a + 2 * q) := by
  have he := Nat.sub_add_cancel h
  nlinarith only [congrArg (fun x => a * c * x) he, congrArg (fun x => c * x) (pair_scale a).2]

theorem picked (a q c : ℕ) (h : c ≤ q) :
    c * (choose2 a + a * (q - c)) ≤ intercept a q := by
  let u := pick a q
  have hu : u ≤ q := min_le_left _ _
  have he := quadratic a q c h
  have hf := quadratic a q u hu
  change _ ≤ u * (choose2 a + a * (q - u))
  rcases lt_trichotomy c u with hc | heq | hc
  · have hv : 1 + 2 * c + 2 * u ≤ a + 2 * q := by unfold u pick at *; omega
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hc.le
    have hx := Nat.mul_le_mul_left (a * t) hv
    rw [ht] at hx hf ⊢
    nlinarith only [he, hf, hx]
  · rw [heq]
  · have hv : a + 2 * q ≤ 1 + 2 * c + 2 * u := by unfold u pick at *; omega
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hc.le
    have hx := Nat.mul_le_mul_left (a * t) hv
    rw [ht] at hx he ⊢
    nlinarith only [he, hf, hx]

theorem row_dominates (a b c d : ℕ) :
    link a b c d + best d ≤ row (a + b + c) d := by
  let s := a + b + c
  have hm : a ∈ Finset.range (s + 1) := Finset.mem_range.mpr (by unfold s; omega)
  have h : intercept a (s - a) + d * (a * (s - a)) ≤ envelope s d :=
    Finset.le_sup (f := fun i => intercept i (s - i) + d * (i * (s - i))) hm
  rw [show s - a = b + c by unfold s; omega] at h
  have hp := picked a (b + c) c (by omega)
  rw [Nat.add_sub_cancel] at hp
  change link a b c d + best d ≤ row s d
  unfold row link
  dsimp [s] at *
  nlinarith only [h, hp]

theorem row_attained (s d : ℕ) :
    ∃ a q, s = a + q ∧ row s d = link a (q - pick a q) (pick a q) d + best d := by
  let f := fun i => intercept i (s - i) + d * (i * (s - i))
  obtain ⟨a, ha, high⟩ := (Finset.range (s + 1)).exists_max_image f
    ⟨0, Finset.mem_range.mpr (by omega)⟩
  have he : envelope s d = f a := le_antisymm (Finset.sup_le high) (Finset.le_sup (f := f) ha)
  have h := Finset.mem_range.mp ha
  have hq : s = a + (s - a) := by omega
  have hp : pick a (s - a) ≤ s - a := min_le_left _ _
  refine ⟨a, s - a, hq, ?_⟩
  rw [row, he, link, Nat.add_assoc a, Nat.sub_add_cancel hp, ← hq]
  unfold f intercept
  ring

theorem row_optimum (n : ℕ) (h : 2 ≤ n) :
    (∀ s d, 0 < s → 0 < d → s + d = n → row s d ≤ best n) ∧
    ∃ s d, 0 < s ∧ 0 < d ∧ s + d = n ∧ row s d = best n := by
  have upper : ∀ s d, 0 < s → 0 < d → s + d = n → row s d ≤ best n := by
    rintro s d hs hd rfl
    obtain ⟨a, q, rfl, he⟩ := row_attained s d
    have hp : pick a q ≤ q := min_le_left _ _
    rw [he]
    simpa only [Nat.add_assoc a, Nat.sub_add_cancel hp] using
      best_upper a (q - pick a q) (pick a q) d (by omega) hd
  obtain ⟨a, b, c, d, ht, hd, hl, he⟩ := best_witness n h
  have hs : 0 < a + b + c := by omega
  exact ⟨upper, _, _, hs, hd, ht, le_antisymm (upper _ _ hs hd ht)
    (he.trans_le (row_dominates a b c d))⟩

theorem slope_order (s a b : ℕ) (h : a < b) (k : 2 * b ≤ s) :
    a * (s - a) < b * (s - b) := by
  have hx := Nat.mul_lt_mul_of_pos_right h (by omega : 0 < s - b - a)
  have hs : s - a = b + (s - b - a) := by omega
  have ht : s - b = a + (s - b - a) := by omega
  nlinarith only [hx, congrArg (fun x => a * x) hs, congrArg (fun x => b * x) ht]

/-- The middle line never improves the upper envelope. -/
theorem discard_middle (p q r u v w t : ℤ) (hp : p < q) (hq : q < r)
    (h : (u - v) * (r - q) ≥ (v - w) * (q - p)) :
    v + t * q ≤ max (u + t * p) (w + t * r) := by
  by_contra! hx
  rw [max_lt_iff] at hx
  nlinarith only [h, mul_lt_mul_of_pos_right hx.1 (sub_pos.mpr hq),
    mul_lt_mul_of_pos_right hx.2 (sub_pos.mpr hp)]

theorem discard_front (p q u v t t' : ℤ) (hp : p < q) (ht : t ≤ t')
    (h : u + t * p ≤ v + t * q) : u + t' * p ≤ v + t' * q := by
  nlinarith only [h, mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hp.le)]

end FullTripletDP
