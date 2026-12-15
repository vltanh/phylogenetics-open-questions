module
public import EPARateScalerFocus.Main
public section

namespace EPARateScalerFocusChallenge
open EPARateScalerFocus Finset Filter Topology
open scoped Classical

section
theorem scaler_index_relation (rates start localSite rate : ℕ)
    (hrates : 1 ≤ rates) (hrate : rate < rates) :
    correctIndex rates start localSite rate =
      observedIndex rates start localSite rate + (rates - 1) * start :=
  EPARateScalerFocus.scaler_index_relation rates start localSite rate hrates hrate
end

section
theorem scaler_layout_agrees (rates start localSite rate : ℕ)
    (hrates : 1 ≤ rates) (hrate : rate < rates) :
    correctIndex rates start localSite rate = observedIndex rates start localSite rate ↔
      start = 0 ∨ rates = 1 :=
  EPARateScalerFocus.scaler_layout_agrees rates start localSite rate hrates hrate
end

section
theorem scaler_shift_round_trip (rates : ℕ) (perRate : Bool) (offset : ℤ) :
    scalerShift rates perRate offset + scalerShift rates perRate (-offset) = 0 :=
  EPARateScalerFocus.scaler_shift_round_trip rates perRate offset
end

section
theorem exact_compensation (scale contribution : ℝ) (counter counterError : ℤ)
    (hs : 1 < scale) :
    scale ^ counter * contribution * scale ^ (-(counter + counterError)) =
      contribution * scale ^ (-counterError) :=
  EPARateScalerFocus.exact_compensation scale contribution counter counterError hs
end

section
theorem mixture_score_bounds {Rate : Type*} [Fintype Rate] [Nonempty Rate]
    (scale : ℝ) (contribution : Rate → ℝ) (δ : Rate → ℤ) (m M : ℤ)
    (hs : 1 < scale) (positive : ∀ r, 0 < contribution r)
    (errors : ∀ r, m ≤ δ r ∧ δ r ≤ M) :
    scale ^ (-M) ≤ recoveredSite scale contribution δ / (∑ r, contribution r) ∧
      recoveredSite scale contribution δ / (∑ r, contribution r) ≤ scale ^ (-m) :=
  EPARateScalerFocus.mixture_score_bounds scale contribution δ m M hs positive errors
end

section
theorem strict_rank_stability {Edge : Type*} (truth observed : Edge → ℝ)
    (best : Edge) (E : ℝ) (hE : 0 ≤ E)
    (bound : ∀ e, |observed e - truth e| ≤ E)
    (margin : ∀ e, e ≠ best → 2 * E < truth best - truth e) :
    ∀ e, e ≠ best → observed e < observed best :=
  EPARateScalerFocus.strict_rank_stability truth observed best E hE bound margin
end

section
theorem effective_range {Rate : Type*} [Fintype Rate] [Nonempty Rate]
    (cap : ℕ) (c d : Rate → ℤ) (m M : ℤ)
    (errors : ∀ r, m ≤ d r - c r ∧ d r - c r ≤ M) (r : Rate) :
    m ≤ effective cap d r - effective cap c r ∧
      effective cap d r - effective cap c r ≤ M :=
  EPARateScalerFocus.effective_range cap c d m M errors r
end

section
theorem capped_log_bounds {Rate : Type*} [Fintype Rate] [Nonempty Rate]
    (scale : ℝ) (cap : ℕ) (scaled : Rate → ℝ) (c d : Rate → ℤ) (m M : ℤ)
    (hs : 1 < scale) (hn : ∀ r, 0 ≤ scaled r) (hp : 0 < ∑ r, scaled r)
    (errors : ∀ r, m ≤ d r - c r ∧ d r - c r ≤ M) :
    -(M : ℝ) * Real.log scale ≤
      Real.log (cappedSite scale cap scaled d) - Real.log (cappedSite scale cap scaled c) ∧
    Real.log (cappedSite scale cap scaled d) - Real.log (cappedSite scale cap scaled c) ≤
      -(m : ℝ) * Real.log scale :=
  EPARateScalerFocus.capped_log_bounds scale cap scaled c d m M hs hn hp errors
end

section
theorem capped_common_error {Rate : Type*} [Fintype Rate] [Nonempty Rate]
    (scale : ℝ) (cap : ℕ) (scaled : Rate → ℝ) (c : Rate → ℤ) (δ : ℤ)
    (hs : 1 < scale) (hn : ∀ r, 0 ≤ scaled r) (hp : 0 < ∑ r, scaled r) :
    Real.log (cappedSite scale cap scaled (fun r => c r + δ)) -
      Real.log (cappedSite scale cap scaled c) = -(δ : ℝ) * Real.log scale :=
  EPARateScalerFocus.capped_common_error scale cap scaled c δ hs hn hp
end

section
theorem optimized_bounds {X : Type*} [Nonempty X] (f g : X → ℝ) (l u : ℝ)
    (hf : BddAbove (Set.range f)) (err : ∀ x, l ≤ g x - f x ∧ g x - f x ≤ u) :
    BddAbove (Set.range g) ∧
      l ≤ (⨆ x, g x) - (⨆ x, f x) ∧ (⨆ x, g x) - (⨆ x, f x) ≤ u :=
  EPARateScalerFocus.optimized_bounds f g l u hf err
end

section
theorem optimized_ranking {Edge X : Type*} [Nonempty X] (f g : Edge → X → ℝ)
    (l u : Edge → ℝ) (best : Edge) (hf : ∀ e, BddAbove (Set.range (f e)))
    (err : ∀ e x, l e ≤ g e x - f e x ∧ g e x - f e x ≤ u e)
    (gap : ∀ e, e ≠ best → u e - l best < (⨆ x, f best x) - (⨆ x, f e x)) :
    ∀ e, e ≠ best → (⨆ x, g e x) < (⨆ x, g best x) :=
  EPARateScalerFocus.optimized_ranking f g l u best hf err gap
end

section
theorem unknown_extension {State : Type*} [Fintype State]
    (a b c t : State → State → ℝ) (f g : State → ℝ)
    (trans : ∀ i, ∑ j, t i j = 1) (comp : ∀ i k, ∑ j, a i j * b j k = c i k) :
    (∑ i, ∑ k, f i * (∑ j, a i j * b j k * (∑ h, t j h)) * g k) =
      ∑ i, ∑ k, f i * c i k * g k :=
  EPARateScalerFocus.unknown_extension a b c t f g trans comp
end

section
theorem capped_total_bounds {Site Rate : Type*} [Fintype Site] [Fintype Rate] [Nonempty Rate]
    (scale : ℝ) (cap : ℕ) (w : Site → ℝ) (scaled : Site → Rate → ℝ)
    (c d : Site → Rate → ℤ) (m M : Site → ℤ)
    (hs : 1 < scale) (hw : ∀ i, 0 ≤ w i)
    (hn : ∀ i r, 0 ≤ scaled i r) (hp : ∀ i, 0 < ∑ r, scaled i r)
    (errors : ∀ i r, m i ≤ d i r - c i r ∧ d i r - c i r ≤ M i) :
    (∑ i, w i * (-(M i : ℝ) * Real.log scale)) ≤
      (∑ i, w i * Real.log (cappedSite scale cap (scaled i) (d i))) -
      (∑ i, w i * Real.log (cappedSite scale cap (scaled i) (c i))) ∧
    (∑ i, w i * Real.log (cappedSite scale cap (scaled i) (d i))) -
      (∑ i, w i * Real.log (cappedSite scale cap (scaled i) (c i))) ≤
      ∑ i, w i * (-(m i : ℝ) * Real.log scale) :=
  EPARateScalerFocus.capped_total_bounds scale cap w scaled c d m M hs hw hn hp errors
end

section
theorem relative_cap {Rate : Type*} [Fintype Rate] [Nonempty Rate]
    (cap : ℕ) (c : Rate → ℤ) (r : Rate) :
    effective cap c r = floorCount c + min (c r - floorCount c) (cap : ℤ) :=
  EPARateScalerFocus.relative_cap cap c r
end

end EPARateScalerFocusChallenge
