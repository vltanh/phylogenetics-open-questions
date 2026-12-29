module

public import ExactCycleTest.Tail
public import ExactCycleTest.Restrict
public import ExactCycleTest.Finite
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

open scoped BigOperators
namespace ExactCycleTest

theorem bernstein_continuous (n : ℕ) (b : ℕ → ℝ) :
    Continuous (bernstein n b) := by
  unfold bernstein binom
  apply continuous_finsetSum
  intro i _
  exact continuous_const.mul ((continuous_const.mul (continuous_id.pow _)).mul
    ((continuous_const.sub continuous_id).pow _))

theorem pValue_attained (a : ℝ) (n : ℕ) (y : Counts) (ha : a ≤ 1) :
    ∃ x ∈ Set.Icc a 1, bernstein n (tailControls a n (ratio a n y)) x = pValue a n y ∧
      ∀ z ∈ Set.Icc a 1, bernstein n (tailControls a n (ratio a n y)) z ≤ pValue a n y := by
  let B := bernstein n (tailControls a n (ratio a n y))
  obtain ⟨x, hx, hm⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr ha)
    (bernstein_continuous n (tailControls a n (ratio a n y))).continuousOn
  have hg : IsGreatest (B '' Set.Icc a 1) (B x) := by
    refine ⟨Set.mem_image_of_mem B hx, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hm hz
  have he : pValue a n y = B x := hg.csSup_eq
  exact ⟨x, hx, he.symm, fun _ hz => (hm hz).trans_eq he.symm⟩

theorem pValue_bounds (a : ℝ) (n : ℕ) (y : Counts) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    0 ≤ pValue a n y ∧ pValue a n y ≤ 1 := by
  obtain ⟨x, hx, he, _⟩ := pValue_attained a n y ha'
  rw [← he]
  constructor
  · rw [← bernstein_const n 0 x]
    exact bernstein_mono n (ha.trans hx.1) hx.2 (fun i _ => (controls_range _ _ _ i).1)
  · exact bernstein_upper _ (ha.trans hx.1) hx.2 (fun i _ => (controls_range _ _ _ i).2)

theorem certified_upper (a : ℝ) (n : ℕ) (y : Counts) (u : ℝ) (ha : 0 ≤ a)
    (ha' : a ≤ 1)
    (h : ∀ x ∈ Set.Icc a 1, ∃ l r : ℝ, a ≤ l ∧ l ≤ x ∧ x ≤ r ∧ r ≤ 1 ∧
        ∀ k, k ≤ n → restrict n (tailControls a n (ratio a n y)) l r k ≤ u) :
    pValue a n y ≤ u := by
  obtain ⟨x, hx, he, _⟩ := pValue_attained a n y ha'
  obtain ⟨l, r, hl, hlx, hxr, hr, hm⟩ := h x hx
  rw [← he]
  exact interval_bound n _ l r x u (ha.trans hl) hlx hxr hr hm

theorem composite_size (a : ℝ) (n : ℕ) (p : CF) (u : Counts → ℝ) (α : ℝ)
    (ha : 0 ≤ a) (ha' : a < 1) (hn : 0 < n) (hα : 0 ≤ α)
    (hp : cycleNull a p) (hu : ∀ y, (∑ i, y i) = n → pValue a n y ≤ u y) :
    rejectProb n p u α ≤ α := by
  obtain ⟨i, x, hl, hr, rfl⟩ := hp
  have hs := branch_simplex i (ha.trans hl) hr
  let P : Law ↥(grid n) := ⟨fun c => mass n (branch i x) c,
    fun c => mass_nonneg _ _ _ hs.1,
    (grid_sum (mass n (branch i x))).trans (mass_total n _ hs)⟩
  let score (c : ↥(grid n)) := ratio a n (obs n c)
  let U (c : ↥(grid n)) := u (obs n c)
  have H (c : ↥(grid n)) : tail P score (score c) ≤ U c := by
    have hmax := (pValue_attained a n (obs n c) ha'.le)
    obtain ⟨_, _, _, hmax⟩ := hmax
    refine le_trans ?_ (hu _ (obs_total c.property))
    refine le_trans ?_ (hmax x ⟨hl, hr⟩)
    rw [← tail_polynomial a _ x n i hn ha ha' hl hr, trinomial_grid]
    exact (grid_sum (n := n) (fun d =>
      if ratio a n (obs n d) ≤ ratio a n (obs n c) then mass n (branch i x) d else 0)).le
  refine le_trans ?_ (finite_composite_size P score U α hα H)
  exact (grid_sum (n := n) (fun d =>
    if u (obs n d) ≤ α then mass n (branch i x) d else 0)).ge

theorem exact_size (a : ℝ) (n : ℕ) (p : CF) (α : ℝ)
    (ha : 0 ≤ a) (ha' : a < 1) (hn : 0 < n) (hα : 0 ≤ α)
    (hp : cycleNull a p) :
    rejectProb n p (pValue a n) α ≤ α := by
  exact composite_size a n p _ α ha ha' hn hα hp (fun _ _ => le_rfl)

end ExactCycleTest
