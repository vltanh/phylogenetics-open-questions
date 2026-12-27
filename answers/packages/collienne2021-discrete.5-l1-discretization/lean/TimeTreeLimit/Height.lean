import TimeTreeLimit.Walks

/-! Clipping paths proves that an optional common root-height ceiling does
not change either intrinsic metric between endpoints below the ceiling. -/
namespace TimeTreeLimit

noncomputable section

def clipClock {N : ℕ} (H : ℝ) (u : Clock N) : Clock N := fun i => min (u i) H

def walkBounded {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    (H : ℝ) {x y} : Walk Adj x y → Prop
  | .nil _ u _ => ∀ i, u i ≤ H
  | .segment _ u _ _ _ tail => (∀ i, u i ≤ H) ∧ walkBounded H tail
  | .facet _ _ _ u _ _ _ tail => (∀ i, u i ≤ H) ∧ walkBounded H tail

theorem clip_clock_cone {N : ℕ} {H : ℝ} (hH : 0 ≤ H)
    {u : Clock N} (hu : Cone u) : Cone (clipClock H u) := by
  exact ⟨fun i => le_min (hu.1 i) hH,
    fun i j hij => min_le_min (hu.2 hij) le_rfl⟩

theorem clip_clock_fixed {N : ℕ} {H : ℝ} {u : Clock N}
    (hu : ∀ i, u i ≤ H) : clipClock H u = u := by
  funext i
  exact min_eq_left (hu i)

theorem clip_abs_le (H a b : ℝ) : |min a H-min b H| ≤ |a-b| := by
  by_cases ha : a ≤ H
  · by_cases hb : b ≤ H
    · simp [min_eq_left ha,min_eq_left hb]
    · have hb' : H ≤ b := le_of_lt (lt_of_not_ge hb)
      rw [min_eq_left ha,min_eq_right hb',abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]
      linarith
  · have ha' : H ≤ a := le_of_lt (lt_of_not_ge ha)
    by_cases hb : b ≤ H
    · rw [min_eq_right ha',min_eq_left hb,abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
      linarith
    · have hb' : H ≤ b := le_of_lt (lt_of_not_ge hb)
      simp [min_eq_right ha',min_eq_right hb',abs_nonneg]

theorem clip_l1_le {N : ℕ} (H : ℝ) (u v : Clock N) :
    l1 (clipClock H u) (clipClock H v) ≤ l1 u v := by
  exact Finset.sum_le_sum (fun i hi => clip_abs_le H (u i) (v i))

theorem clip_l2_le {N : ℕ} (H : ℝ) (u v : Clock N) :
    l2 (clipClock H u) (clipClock H v) ≤ l2 u v := by
  have hs : (∑ i, (clipClock H u i-clipClock H v i)^2) ≤
      ∑ i, (u i-v i)^2 := by
    apply Finset.sum_le_sum
    intro i hi
    have h := clip_abs_le H (u i) (v i)
    have hc := sq_abs (clipClock H u i-clipClock H v i)
    have hd := sq_abs (u i-v i)
    have h0 := abs_nonneg (clipClock H u i-clipClock H v i)
    have h1 := abs_nonneg (u i-v i)
    change |clipClock H u i-clipClock H v i| ≤ |u i-v i| at h
    nlinarith
  have h0 := l2_nonneg (clipClock H u) (clipClock H v)
  have h1 := l2_nonneg u v
  have h2 := l2_sq (clipClock H u) (clipClock H v)
  have h3 := l2_sq u v
  nlinarith

def clipWalk {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    (H : ℝ) (hH : 0 ≤ H) {x y} :
    Walk Adj x y → Walk Adj (x.1,clipClock H x.2) (y.1,clipClock H y.2)
  | .nil c u hu => .nil c (clipClock H u) (clip_clock_cone hH hu)
  | .segment c u v hu hv tail =>
      .segment c (clipClock H u) (clipClock H v)
        (clip_clock_cone hH hu) (clip_clock_cone hH hv) (clipWalk H hH tail)
  | .facet c d i u hu tie edge tail =>
      .facet c d i (clipClock H u) (clip_clock_cone hH hu)
        (by simp only [clipClock,tie]) edge (clipWalk H hH tail)

theorem clip_walk_bounded {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    (H : ℝ) (hH : 0 ≤ H) {x y} (w : Walk Adj x y) :
    walkBounded H (clipWalk H hH w) := by
  induction w with
  | nil c u hu => exact fun i => min_le_right _ _
  | segment c u v hu hv tail ih => exact ⟨fun i => min_le_right _ _,ih⟩
  | facet c d i u hu tie edge tail ih => exact ⟨fun i => min_le_right _ _,ih⟩

theorem clip_walk_cost {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    (H : ℝ) (hH : 0 ≤ H) (norm : Clock N → Clock N → ℝ)
    (contract : ∀ u v, norm (clipClock H u) (clipClock H v) ≤ norm u v)
    {x y} (w : Walk Adj x y) :
    walkCost norm (clipWalk H hH w) ≤ walkCost norm w := by
  induction w with
  | nil c u hu => simp [clipWalk,walkCost]
  | segment c u v hu hv tail ih => exact add_le_add (contract u v) ih
  | facet c d i u hu tie edge tail ih => exact ih

/-- Every competitor has an endpoint-preserving bounded competitor no longer
than it. Instantiating norm with l1 or l2 gives height-cap invariance of infima. -/
theorem bounded_competitor {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    (H : ℝ) (hH : 0 ≤ H) (norm : Clock N → Clock N → ℝ)
    (contract : ∀ u v, norm (clipClock H u) (clipClock H v) ≤ norm u v)
    {x y : C × Clock N} (hx : ∀ i, x.2 i ≤ H) (hy : ∀ i, y.2 i ≤ H)
    (w : Walk Adj x y) :
    ∃ q : Walk Adj x y, walkBounded H q ∧ walkCost norm q ≤ walkCost norm w := by
  have h : ∃ q : Walk Adj (x.1,clipClock H x.2) (y.1,clipClock H y.2),
      walkBounded H q ∧ walkCost norm q ≤ walkCost norm w :=
    ⟨clipWalk H hH w,clip_walk_bounded H hH w,clip_walk_cost H hH norm contract w⟩
  have ex : (x.1,clipClock H x.2) = x := Prod.ext rfl (clip_clock_fixed hx)
  have ey : (y.1,clipClock H y.2) = y := Prod.ext rfl (clip_clock_fixed hy)
  rwa [ex, ey] at h

end

end TimeTreeLimit
