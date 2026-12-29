module

public import FilteredBinary.Main
public import FilteredBinary.ClockDefs

@[expose] public section

namespace FilteredBinary

lemma clock_line (q : Coordinates) (hq : Admissible q) (z : ℝ) :
    s q * fiberY q z = h q + r q * z := by
  unfold fiberY
  exact mul_div_cancel₀ _ (ne_of_gt (data_positive q hq).2.2)

theorem clock_test (q : Coordinates) (hq : Admissible q) (z : ℝ)
    (hz : 1 < z) (hw : 1 < fiberY q z) (j : Placement) :
    Clock (fiber q z) j ↔ clockTest q z j := by
  let w := fiberY q z
  have hp : 0 < z + 1 := by linarith
  have hw' : 0 < w + 1 := by unfold w; linarith
  let d := (z + 1) * (w + 1)
  have hd : 0 < d := mul_pos hp hw'
  have hl : d * ((fiber q z).A - (fiber q z).B) = leftGap q z := by
    change (z + 1) * (w + 1) * ((z - s q) / (z + 1) -
      (z * w - t q) / ((z + 1) * (w + 1))) = _
    unfold leftGap
    field_simp
    have hc : s q * w = h q + r q * z := clock_line q hq z
    linarith only [hc]
  have hr : d * ((fiber q z).C - (fiber q z).B) = rightGap q z := by
    change (z + 1) * (w + 1) * ((w - r q) / (w + 1) -
      (z * w - t q) / ((z + 1) * (w + 1))) = (1 - s q) * w + t q - r q + h q
    field_simp
    have hc : s q * w = h q + r q * z := clock_line q hq z
    linarith only [hc]
  have hx : (fiber q z).A < (fiber q z).x ↔ 1 < s q := by
    change (z - s q) / (z + 1) < (z - 1) / (z + 1) ↔ _
    rw [div_lt_div_iff_of_pos_right hp, sub_lt_sub_iff_left]
  have hy : (fiber q z).C < (fiber q z).y ↔ 1 < r q := by
    change (w - r q) / (w + 1) < (w - 1) / (w + 1) ↔ _
    rw [div_lt_div_iff_of_pos_right hw', sub_lt_sub_iff_left]
  unfold Clock clockTest
  rw [hx, hy, and_left_comm, ← hl, ← hr]
  cases j with
  | left | right =>
    simp only [mul_eq_zero, hd.ne', false_or, sub_eq_zero, mul_pos_iff_of_pos_left hd,
      sub_pos]
  | middle =>
    simp only [mul_right_inj' hd.ne', sub_left_inj, show ∀ a : ℝ, d * a < 0 ↔ a < 0 from
      fun a => by simpa only [mul_zero] using (show d * a < d * 0 ↔ a < 0 from
        mul_lt_mul_iff_right₀ hd), sub_neg]

theorem pendant_clock (p : GenericEdges) (hp : ValidGenericEdges p)
    (hc : (p.a = p.b ∧ p.d ≠ p.e ∧ p.a * p.u = p.c) ∨
      (p.d = p.e ∧ p.a ≠ p.b ∧ p.d * p.v = p.c)) :
    Identifiable p := by
  have one (a u : ℝ) (ha : 0 < a) (hu : u < 1) (he : a * u = p.c) :
      a * u * (1 + p.c ^ 2) ≠ p.c * (1 + a ^ 2) := by
    have hcp := hp.2.2.2.2.1
    have hca : p.c < a := he ▸ mul_lt_of_lt_one_right ha hu
    have hsq : p.c ^ 2 < a ^ 2 := by nlinarith only [hca,hcp]
    rw [he]
    exact ne_of_lt (mul_lt_mul_of_pos_left (by linarith only [hsq]) hcp)
  rcases hc with ⟨hl,hr,he⟩ | ⟨hr,hl,he⟩
  · exact (Single.cherry_exception_classification p hp (.inl hl)).2
      (.inl ⟨hl, hr, one p.a p.u hp.1 hp.2.2.2.2.2.2.2.2.2.2.2.1 he⟩)
  · exact (Single.cherry_exception_classification p hp (.inr hr)).2
      (.inr ⟨hr, hl, one p.d p.v hp.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.2.2.2.2 he⟩)

end FilteredBinary
