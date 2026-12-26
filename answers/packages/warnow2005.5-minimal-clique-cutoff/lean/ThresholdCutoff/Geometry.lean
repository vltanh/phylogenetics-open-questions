module

public import ThresholdCutoff.GeometryDefs

@[expose] public section

open ThresholdCutoff Finset

namespace ThresholdCutoffProof


variable {X E : Type} {s : E → X → Bool} {w : E → ℚ} {a b c e : X}


def diff (p q : Bool) (w : ℚ) : ℚ := if p = q then 0 else w

theorem cut_bound (z : ℚ) (hz : 0 ≤ z) (u : X → Bool)
    (h : ¬ Splits u a c b e) :
    diff (u a) (u b) z + diff (u c) (u e) z ≤ diff (u a) (u c) z + diff (u b) (u e) z := by
  unfold Splits at h
  generalize u a = p, u b = q, u c = r, u e = t at *
  cases p <;> cases q <;> cases r <;> cases t <;> simp_all [diff]

theorem cut_gap (z : ℚ) (u : X → Bool) (h : Splits u a b c e) :
    diff (u a) (u b) z + diff (u c) (u e) z + 2*z =
    diff (u a) (u c) z + diff (u b) (u e) z := by
  obtain ⟨ha,hb,hc⟩ := h
  simp [diff,← ha,← hb,hc,two_mul]

variable [Fintype E]

theorem as_sum (s : E → X → Bool) (w : E → ℚ) (x y : X) :
    cutDist s w x y = ∑ i, diff (s i x) (s i y) (w i) := by
  simp [cutDist,pathDistance,cutPath,sum_filter,diff]

theorem cut_symm (s : E → X → Bool) (w : E → ℚ) : SymmDist (cutDist s w) := by
  intro a b
  rw [as_sum,as_sum]
  exact sum_congr rfl (fun i _ => by simp [diff,eq_comm])

theorem if_absent (hw : ∀ i, 0 < w i) (h : ¬ Supports s a c b e) :
    cutDist s w a b + cutDist s w c e ≤ cutDist s w a c + cutDist s w b e := by
  simp only [as_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => cut_bound _ (hw i).le _ (fun hi => h ⟨i,hi⟩)

theorem displayed_cut (hw : ∀ i, 0 < w i) (h : Display (cutDist s w) a b c e) :
    Supports s a b c e := by
  by_contra hh
  exact (not_le.mpr (lt_min_iff.mp h.2).1) (if_absent hw hh)

theorem single_gap (hs : Compatible s) (hw : ∀ i, 0 < w i)
    (i : E) (hi : Splits (s i) a b c e) :
    cutDist s w a b + cutDist s w c e + 2*w i ≤ cutDist s w a c + cutDist s w b e := by
  classical
  have hgap := cut_gap (w i) _ hi
  have hrest := sum_le_sum (s := univ.erase i) fun j _ =>
    cut_bound (w j) (hw j).le (s j) (hs _ _ _ _ _ _ hi)
  simp only [as_sum,← sum_add_distrib]
  rw [← add_sum_erase _ _ (mem_univ i)]
  conv_rhs => rw [← add_sum_erase _ _ (mem_univ i)]
  linarith

theorem paired_gap (hs : Compatible s) (hw : ∀ i, 0 < w i)
    (i : E) (hi : Splits (s i) a b c e) :
    cutDist s w a b + cutDist s w c e + 2*w i ≤
      min (cutDist s w a c + cutDist s w b e) (cutDist s w a e + cutDist s w b c) := by
  apply le_min (single_gap hs hw i hi)
  have hi' : Splits (s i) a b e c := by unfold Splits at *; grind
  rw [cut_symm s w c e]
  exact single_gap hs hw i hi'

theorem cut_display (hs : Compatible s) (hw : ∀ i, 0 < w i)
    (hd : Distinct a b c e) (h : Supports s a b c e) : Display (cutDist s w) a b c e := by
  obtain ⟨i,hi⟩ := h
  exact ⟨hd,lt_of_lt_of_le (by linarith [hw i]) (paired_gap hs hw i hi)⟩

/-- Compatible cuts realize the symmetric four-point inequalities for any positive weights. -/
theorem compatible_metric {X E : Type} [Fintype E] (s : E → X → Bool) (w : E → ℚ)
    (hs : Compatible s) (hw : ∀ i, 0 < w i) :
    SymmDist (cutDist s w) ∧ TreeIneq (cutDist s w) := by
  refine ⟨cut_symm _ _,?_⟩
  intro a b c e
  by_cases h : Supports s a c b e
  · obtain ⟨i,hi⟩ := h
    have ha : ¬ Supports s a e b c := by
      rintro ⟨j,hj⟩
      exact hs i j a c e b (by unfold Splits at *; grind) (by unfold Splits at *; grind)
    rw [cut_symm s w c e]
    exact le_max_of_le_right (if_absent hw ha)
  exact le_max_of_le_left (if_absent hw h)

theorem supports_margin (hs : Compatible s) (hw : ∀ i, 0 < w i)
    {δ : ℚ} (hh : Heavy s w δ) (hd : Distinct a b c e) (h : Supports s a b c e) :
    cutDist s w a b + cutDist s w c e + 4*δ <
      min (cutDist s w a c + cutDist s w b e) (cutDist s w a e + cutDist s w b c) := by
  obtain ⟨i,hi⟩ := h
  exact lt_of_lt_of_le (by linarith [hh _ _ _ _ _ hd hi]) (paired_gap hs hw i hi)

/-- Internal weights above twice the error suffice for strict quartet margins. -/
theorem binary_margin {X E : Type} [Fintype E] (s : E → X → Bool) (w : E → ℚ)
    (δ : ℚ) (hs : Compatible s) (hb : BinaryCuts s)
    (hw : ∀ i, 0 < w i) (hh : Heavy s w δ) : Margin (cutDist s w) δ := by
  intro a b c e hd
  rcases hb _ _ _ _ hd with h|h|h
  · exact .inl (supports_margin hs hw hh hd h)
  · right; left
    rw [cut_symm s w b c]
    exact supports_margin hs hw hh (by unfold Distinct at *; grind) h
  · right; right
    rw [cut_symm s w c e,cut_symm s w b e]
    exact supports_margin hs hw hh (by unfold Distinct at *; grind) h

end ThresholdCutoffProof
