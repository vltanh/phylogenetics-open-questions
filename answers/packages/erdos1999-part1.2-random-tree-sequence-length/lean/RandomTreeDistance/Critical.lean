module
public import RandomTreeDistance.Window
public import RandomTreeDistance.Saturate
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RandomTreeDistance
open Finset Filter MeasureTheory
open scoped Classical

private theorem critical_mass (E : WeightedExperiment) (hE : E.thresholdBounds)
    (n k : ℕ) (A : Set (E.Model n)) (hA : @MeasurableSet _ (E.measurableModel n) A) (x : ℝ) :
    ((∀ t ∈ A, x ≤ E.success n t k) → (E.law n A).toReal * x ≤ E.jointSuccess n k) ∧
    ((∀ t ∈ A, E.success n t k ≤ 1-x) → E.jointSuccess n k ≤ 1 - (E.law n A).toReal * x) := by
  obtain ⟨prob,_,_,meas,bd,_,_⟩ := hE
  let _ := E.measurableModel n
  have hp : IsProbabilityMeasure (E.law n) := prob n
  have hs : Integrable (fun t => E.success n t k) (E.law n) := by
    refine (integrable_const (1 : ℝ)).mono' (meas n k).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (bd n t k).1]
    exact (bd n t k).2
  have h₁ : Integrable (fun _ => (1 : ℝ)) (E.law n) := integrable_const _
  have hi : Integrable (fun t => A.indicator (1 : E.Model n → ℝ) t * x) (E.law n) :=
    (h₁.indicator hA).mul_const _
  constructor
  · intro lower
    have h := integral_mono hi hs (by
      intro t
      change A.indicator 1 t * x ≤ E.success n t k
      by_cases ht : t ∈ A
      · rw [Set.indicator_of_mem ht, Pi.one_apply, one_mul]
        exact lower t ht
      · rw [Set.indicator_of_notMem ht, zero_mul]
        exact (bd n t k).1)
    rw [integral_mul_const, integral_indicator_one hA] at h
    exact h
  · intro upper'
    have h := integral_mono hs (h₁.sub hi) (by
      intro t
      change E.success n t k ≤ 1 - A.indicator 1 t * x
      by_cases ht : t ∈ A
      · rw [Set.indicator_of_mem ht, Pi.one_apply, one_mul]
        exact upper' t ht
      · rw [Set.indicator_of_notMem ht, zero_mul, sub_zero]
        exact (bd n t k).2)
    simp only [Pi.sub_apply, integral_sub h₁ hi, integral_const, probReal_univ, one_smul,
      integral_mul_const, integral_indicator_one hA] at h
    exact h

private theorem critical_range (E : WeightedExperiment) (hE : E.thresholdBounds)
    (n k : ℕ) : 0 ≤ E.jointSuccess n k ∧ E.jointSuccess n k ≤ 1 := by
  obtain ⟨lo,hi⟩ := critical_mass E hE n k Set.univ MeasurableSet.univ 0
  have bd := hE.2.2.2.2.1
  exact ⟨by simpa using lo (fun t _ => (bd n t k).1),
    by simpa using hi (fun t _ => by simpa using (bd n t k).2)⟩

theorem windowConfidence (E : WeightedExperiment)
    (tree : ∀ n, 4 ≤ n → E.Model n → WeightedTree (Fin n))
    (B a p : ℝ) (h : ℕ → ℝ) (hB : 0 < B) (ha : 0 < a) (hp : 0 < p)
    (hmin : ∀ n, a ≤ E.minLength n)
    (hm : E.treeModel B tree) (hw : E.windowLaw tree p h)
    (hh : Tendsto h atTop atTop) :
    (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ᶠ n in atTop, ∀ k : ℕ, 0 < k →
      (Real.log k - 4*h n ≤ -R → E.jointSuccess n k ≤ ε) ∧
      (R ≤ Real.log k - 4*h n → 1 - ε ≤ E.jointSuccess n k)) ∧
    (∀ L : ℝ, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ k : ℕ, 0 < k →
      Real.log k - 4*h n ≤ L → E.jointSuccess n k ≤ 1 - δ) := by
  have hE := treeBounds E tree B hB hm
  have trees := hm.2.2.2.2.2.2
  constructor
  · intro ε hε
    let e := min (ε/2) (1/2)
    have he : 0 < e := lt_min (half_pos hε) (by norm_num)
    have he' : e ≤ 1/2 := min_le_right _ _
    obtain ⟨C,hC,events⟩ := hw e he
    obtain ⟨r,hr⟩ := hE.2.2.2.2.2.1 e he
    let H := Real.log (2048 * p / (min 1 a)^2)
    let R := max (2*(r+C)) (H+(Real.log C - Real.log e)/p)
    refine ⟨R, ?_⟩
    filter_upwards [eventually_ge_atTop 4, events] with n hn event
    obtain ⟨A,hA,mass,window⟩ := event hn
    intro k hk
    obtain ⟨lo,hi⟩ := critical_mass E hE n k A hA (1-e)
    have good : 1-ε ≤ (E.law n A).toReal * (1-e) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right mass (show 0 ≤ 1-e by linarith))
      linarith only [sq_nonneg e, show e ≤ ε/2 from min_le_left _ _]
    constructor
    · intro small
      refine le_trans (hi ?_) (by linarith only [good])
      intro t ht
      apply le_trans _ (show e ≤ 1-(1-e) by linarith)
      apply hr n t k hk
      rw [(trees n hn t).1]
      have hd := (window t ht).1
      have hR : 2*(r+C) ≤ R := le_max_left _ _
      linarith only [hd,small,hR]
    · intro big
      refine good.trans (lo ?_)
      intro t ht
      refine le_trans ?_ (((trees n hn t).2.2 k hk).1)
      refine le_trans ?_ (windowFloor _ _ a _ p _ _ hk ha (hmin n) hp (window t ht))
      apply sub_le_sub_left
      apply (Real.log_le_log_iff (by positivity) he).mp
      rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp]
      have hR : H+(Real.log C - Real.log e)/p ≤ R := le_max_right _ _
      have d := (div_le_iff₀ hp).mp (le_sub_iff_add_le'.mpr (hR.trans big))
      unfold H at d
      linarith only [d]
  · intro L
    obtain ⟨C,_,events⟩ := hw (1/2) (by norm_num)
    let x := Real.exp (-2 * Real.exp (L + 2*C)) / 4
    have hx : 0 < x := by unfold x; positivity
    refine ⟨x/2,half_pos hx,?_⟩
    filter_upwards [eventually_ge_atTop 4, events, hh.eventually_ge_atTop ((1+C)/2)]
      with n hn event height
    obtain ⟨A,hA,mass,window⟩ := event hn
    intro k hk hL
    have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
    refine le_trans ((critical_mass E hE n k A hA x).2 ?_) ?_
    · intro t ht
      exact ((trees n hn t).2.2 k hk).2.trans
        (windowObstruction _ _ _ C L hk (window t ht).1 (by linarith only [height]) hL)
    · linarith only [mul_le_mul_of_nonneg_right mass hx.le]

theorem criticalConsistency (E : WeightedExperiment)
    (tree : ∀ n, 4 ≤ n → E.Model n → WeightedTree (Fin n))
    (B a p : ℝ) (h : ℕ → ℝ) (hB : 0 < B) (ha : 0 < a) (hp : 0 < p)
    (hmin : ∀ n, a ≤ E.minLength n)
    (hm : E.treeModel B tree) (hw : E.windowLaw tree p h)
    (hh : Tendsto h atTop atTop)
    (k : ℕ → ℕ) (hk : ∀ n, 0 < k n) :
    (Tendsto (fun n => E.jointSuccess n (k n)) atTop (nhds 1) ↔
       Tendsto (fun n => Real.log (k n) - 4*h n) atTop atTop) ∧
    (Tendsto (fun n => Real.log (k n) - 4*h n) atTop atBot →
       Tendsto (fun n => E.jointSuccess n (k n)) atTop (nhds 0)) := by
  obtain ⟨tails,gap⟩ := windowConfidence E tree B a p h hB ha hp hmin hm hw hh
  have bounds := critical_range E (treeBounds E tree B hB hm)
  constructor
  · constructor
    · intro success
      apply tendsto_atTop.mpr
      intro L
      obtain ⟨δ,hδ,loss⟩ := gap L
      filter_upwards [loss,success.eventually_const_lt (show 1-δ < 1 by linarith)]
        with n fail high
      exact le_of_not_gt fun hlt => (not_le_of_gt high) (fail _ (hk n) hlt.le)
    · intro growth
      refine tendsto_order.mpr ⟨fun l hl => ?_,fun u hu => ?_⟩
      · obtain ⟨R,hR⟩ := tails ((1-l)/2) (by linarith)
        filter_upwards [hR,growth.eventually_ge_atTop R] with n hlarge high
        exact lt_of_lt_of_le (by linarith only [hl]) ((hlarge _ (hk n)).2 high)
      · exact Eventually.of_forall fun n => (bounds n _).2.trans_lt hu
  · intro small
    refine tendsto_order.mpr ⟨fun l hl => ?_,fun u hu => ?_⟩
    · exact Eventually.of_forall fun n => hl.trans_le (bounds n _).1
    · obtain ⟨R,hR⟩ := tails (u/2) (half_pos hu)
      filter_upwards [hR,small.eventually_le_atBot (-R)] with n hlarge low
      exact ((hlarge _ (hk n)).1 low).trans_lt (half_lt_self hu)

end RandomTreeDistance
