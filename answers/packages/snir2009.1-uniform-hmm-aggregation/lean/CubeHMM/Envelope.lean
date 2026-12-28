module

public import CubeHMM.BeamDefs

@[expose] public section

namespace CubeHMM

variable {X : Type*} [Fintype X]

theorem emit_nonneg (a : Frame X) (z : X) : 0 ≤ a.emit z :=
  a.lo_nonneg.trans (a.range z).1

theorem advance_nonneg (a : Frame X) {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) (y : X) :
    0 ≤ advance a p y := by
  exact mul_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (hp x) (a.move_nonneg x y))
    (emit_nonneg a y)

theorem envelope_nonneg {c : Frame X → ℝ} (hc : ∀ a, 0 ≤ c a) (r : List (Frame X)) :
    0 ≤ envelope c r := by
  induction r with
  | nil => simp [envelope]
  | cons a r ih =>
    simpa only [envelope, List.map_cons, List.prod_cons] using mul_nonneg (hc a) ih

theorem advance_interval (a : Frame X) (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) :
    (∑ x, p x) * a.lo ≤ (∑ y, advance a p y) ∧
      (∑ y, advance a p y) ≤ (∑ x, p x) * a.hi := by
  have h : (∑ y, ∑ x, p x * a.move x y) = ∑ x, p x := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, a.stochastic, mul_one]
  rw [← h, Finset.sum_mul, Finset.sum_mul]
  have h0 (y : X) : 0 ≤ ∑ x, p x * a.move x y :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hp x) (a.move_nonneg x y)
  constructor
  · exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (a.range y).1 (h0 y)
  · exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (a.range y).2 (h0 y)

theorem suffix_interval (r : List (Frame X)) (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) :
    (∑ x, p x) * envelope Frame.lo r ≤ full r p ∧
      full r p ≤ (∑ x, p x) * envelope Frame.hi r := by
  induction r generalizing p with
  | nil => simp [full, envelope]
  | cons a r ih =>
    have h := ih (advance a p) (advance_nonneg a hp)
    have b := advance_interval a p hp
    have h₁ := mul_le_mul_of_nonneg_right b.1 (envelope_nonneg Frame.lo_nonneg r)
    have h₂ := mul_le_mul_of_nonneg_right b.2 (envelope_nonneg Frame.hi_nonneg r)
    simpa only [envelope, List.map_cons, List.prod_cons, mul_assoc, full] using
      And.intro (h₁.trans h.1) (h.2.trans h₂)

theorem full_add (r : List (Frame X)) (p q : X → ℝ) :
    full r (p + q) = full r p + full r q := by
  induction r generalizing p q with
  | nil => simp [full, Finset.sum_add_distrib]
  | cons a r ih =>
    have h : advance a (p + q) = advance a p + advance a q := by
      funext y
      simp [advance, add_mul, Finset.sum_add_distrib]
    simp only [full, h, ih]

theorem full_nonneg (r : List (Frame X)) (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) :
    0 ≤ full r p :=
  (mul_nonneg (Finset.sum_nonneg (fun x _ => hp x))
    (envelope_nonneg Frame.lo_nonneg r)).trans (suffix_interval r p hp).1

variable [DecidableEq X]

omit [Fintype X] in
theorem restriction_nonneg (A : Finset X) {p : X → ℝ}
    (hp : ∀ x, 0 ≤ p x) (x : X) : 0 ≤ restrictMass A p x := by
  unfold restrictMass
  split <;> simp [hp]

omit [Fintype X] in
theorem removed_nonneg (A : Finset X) {p : X → ℝ}
    (hp : ∀ x, 0 ≤ p x) (x : X) : 0 ≤ (p - restrictMass A p) x := by
  by_cases h : x ∈ A <;> simp [restrictMass, h, hp]

theorem beam_interval (r : List (Frame X)) (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) :
    estimate Frame.lo r p ≤ full r p ∧ full r p ≤ estimate Frame.hi r p := by
  induction r generalizing p with
  | nil => simp [estimate, full]
  | cons a r ih =>
    have h := ih _ (advance_nonneg a (restriction_nonneg a.active hp))
    have b := suffix_interval (a :: r) _ (removed_nonneg a.active hp)
    simp only [Pi.sub_apply, Finset.sum_sub_distrib] at b
    have cut : full (a :: r) p = full (a :: r) (p - restrictMass a.active p) +
        full r (advance a (restrictMass a.active p)) := by
      simpa only [sub_add_cancel, full] using
        full_add (a :: r) (p - restrictMass a.active p) (restrictMass a.active p)
    rw [cut, estimate, estimate]
    exact ⟨add_le_add b.1 h.1, add_le_add b.2 h.2⟩

theorem estimate_exact (r : List (Frame X)) (p : X → ℝ)
    (h : ∀ a ∈ r, a.active = Finset.univ) (c : Frame X → ℝ) :
    estimate c r p = full r p := by
  induction r generalizing p with
  | nil => rfl
  | cons a r ih =>
    have ha : restrictMass a.active p = p := by
      funext x
      simp [restrictMass, h a (by simp)]
    simpa only [estimate, ha, sub_self, zero_mul, zero_add, full] using
      ih (advance a p) (fun t ht => h t (by simp [ht]))

end CubeHMM
