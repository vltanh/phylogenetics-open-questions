module

public import EPARateScalerFocus.Main

@[expose] public noncomputable section

namespace EPARateScalerFocusChallenge

open EPARateScalerFocus Finset Filter
open scoped BigOperators Classical Topology

theorem scaler_index_relation (rates start localSite rate : ℕ)
    (hrates : 1 ≤ rates) (hrate : rate < rates) :
    correctIndex rates start localSite rate =
      observedIndex rates start localSite rate + (rates - 1) * start := by
  exact EPARateScalerFocus.scaler_index_relation rates start localSite rate hrates hrate

theorem scaler_layout_agrees (rates start localSite rate : ℕ)
    (hrates : 1 ≤ rates) (hrate : rate < rates) :
    correctIndex rates start localSite rate = observedIndex rates start localSite rate ↔
      start = 0 ∨ rates = 1 := by
  exact EPARateScalerFocus.scaler_layout_agrees rates start localSite rate hrates hrate

theorem scaler_shift_round_trip (rates : ℕ) (perRate : Bool) (offset : ℤ) :
    scalerShift rates perRate offset + scalerShift rates perRate (-offset) = 0 := by
  exact EPARateScalerFocus.scaler_shift_round_trip rates perRate offset

theorem exact_compensation (scale contribution : ℝ) (counter counterError : ℤ)
    (hs : 1 < scale) :
    scale ^ counter * contribution * scale ^ (-(counter + counterError)) =
      contribution * scale ^ (-counterError) := by
  exact EPARateScalerFocus.exact_compensation scale contribution counter counterError hs

theorem mixture_score_bounds {Rate : Type*} [Fintype Rate] [Nonempty Rate]
    (scale : ℝ) (contribution : Rate → ℝ) (δ : Rate → ℤ) (m M : ℤ)
    (hs : 1 < scale) (positive : ∀ r, 0 < contribution r)
    (errors : ∀ r, m ≤ δ r ∧ δ r ≤ M) :
    scale ^ (-M) ≤ recoveredSite scale contribution δ / (∑ r, contribution r) ∧
      recoveredSite scale contribution δ / (∑ r, contribution r) ≤ scale ^ (-m) := by
  exact EPARateScalerFocus.mixture_score_bounds scale contribution δ m M hs positive errors

theorem strict_rank_stability {Edge : Type*} (truth observed : Edge → ℝ)
    (best : Edge) (E : ℝ) (hE : 0 ≤ E)
    (bound : ∀ e, |observed e - truth e| ≤ E)
    (margin : ∀ e, e ≠ best → 2 * E < truth best - truth e) :
    ∀ e, e ≠ best → observed e < observed best := by
  exact EPARateScalerFocus.strict_rank_stability truth observed best E hE bound margin

theorem effective_range {Rate : Type*} [Fintype Rate] [Nonempty Rate]
    (cap : ℕ) (c d : Rate → ℤ) (m M : ℤ)
    (errors : ∀ r, m ≤ d r - c r ∧ d r - c r ≤ M) (r : Rate) :
    m ≤ effective cap d r - effective cap c r ∧
      effective cap d r - effective cap c r ≤ M := by
  exact EPARateScalerFocus.effective_range cap c d m M errors r

theorem capped_log_bounds {Rate : Type*} [Fintype Rate] [Nonempty Rate]
    (scale : ℝ) (cap : ℕ) (scaled : Rate → ℝ) (c d : Rate → ℤ) (m M : ℤ)
    (hs : 1 < scale) (hn : ∀ r, 0 ≤ scaled r) (hp : 0 < ∑ r, scaled r)
    (errors : ∀ r, m ≤ d r - c r ∧ d r - c r ≤ M) :
    -(M : ℝ) * Real.log scale ≤
      Real.log (cappedSite scale cap scaled d) - Real.log (cappedSite scale cap scaled c) ∧
    Real.log (cappedSite scale cap scaled d) - Real.log (cappedSite scale cap scaled c) ≤
      -(m : ℝ) * Real.log scale := by
  exact EPARateScalerFocus.capped_log_bounds scale cap scaled c d m M hs hn hp errors

theorem capped_common_error {Rate : Type*} [Fintype Rate] [Nonempty Rate]
    (scale : ℝ) (cap : ℕ) (scaled : Rate → ℝ) (c : Rate → ℤ) (δ : ℤ)
    (hs : 1 < scale) (hn : ∀ r, 0 ≤ scaled r) (hp : 0 < ∑ r, scaled r) :
    Real.log (cappedSite scale cap scaled (fun r => c r + δ)) -
      Real.log (cappedSite scale cap scaled c) = -(δ : ℝ) * Real.log scale := by
  exact EPARateScalerFocus.capped_common_error scale cap scaled c δ hs hn hp

theorem optimized_bounds {X : Type*} [Nonempty X] (f g : X → ℝ) (l u : ℝ)
    (hf : BddAbove (Set.range f)) (err : ∀ x, l ≤ g x - f x ∧ g x - f x ≤ u) :
    BddAbove (Set.range g) ∧
      l ≤ (⨆ x, g x) - (⨆ x, f x) ∧ (⨆ x, g x) - (⨆ x, f x) ≤ u := by
  exact EPARateScalerFocus.optimized_bounds f g l u hf err

theorem optimized_ranking {Edge X : Type*} [Nonempty X] (f g : Edge → X → ℝ)
    (l u : Edge → ℝ) (best : Edge) (hf : ∀ e, BddAbove (Set.range (f e)))
    (err : ∀ e x, l e ≤ g e x - f e x ∧ g e x - f e x ≤ u e)
    (gap : ∀ e, e ≠ best → u e - l best < (⨆ x, f best x) - (⨆ x, f e x)) :
    ∀ e, e ≠ best → (⨆ x, g e x) < (⨆ x, g best x) := by
  exact EPARateScalerFocus.optimized_ranking f g l u best hf err gap

theorem unknown_extension {State : Type*} [Fintype State]
    (a b c t : State → State → ℝ) (f g : State → ℝ)
    (trans : ∀ i, ∑ j, t i j = 1) (comp : ∀ i k, ∑ j, a i j * b j k = c i k) :
    (∑ i, ∑ k, f i * (∑ j, a i j * b j k * (∑ h, t j h)) * g k) =
      ∑ i, ∑ k, f i * c i k * g k := by
  exact EPARateScalerFocus.unknown_extension a b c t f g trans comp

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
      ∑ i, w i * (-(m i : ℝ) * Real.log scale) := by
  exact EPARateScalerFocus.capped_total_bounds scale cap w scaled c d m M hs hw hn hp errors

theorem relative_cap {Rate : Type*} [Fintype Rate] [Nonempty Rate]
    (cap : ℕ) (c : Rate → ℤ) (r : Rate) :
    effective cap c r = floorCount c + min (c r - floorCount c) (cap : ℤ) := by
  exact EPARateScalerFocus.relative_cap cap c r

theorem heavy_pair_unique (p : Fin 4 → ℝ) (hn : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (i j k l : Fin 4) (hij : i < j) (hkl : k < l)
    (a : 1 / 8 < p i * p j) (b : 1 / 8 < p k * p l) : (i,j) = (k,l) := by
  exact EPARateScalerFocus.heavy_pair_unique p hn hs i j k l hij hkl a b

theorem cherry_product_bound {J : Type*} (s : Finset J) (u v z : J → Fin 4)
    (p : Fin 4 → Fin 4 → ℝ) (K : ℕ)
    (hn : ∀ a i, 0 ≤ p a i) (hs : ∀ a, ∑ i, p a i = 1)
    (ord : ∀ j ∈ s, u j < v j)
    (rare : ∀ U : Finset (Fin 4 × Fin 4), U.card ≤ 4 →
      K ≤ (s.filter fun j => (u j, v j) ∉ U).card) :
    (2 : ℝ) ^ (2 * s.card + K) * (∏ j ∈ s, p (z j) (u j) * p (z j) (v j)) ≤ 1 := by
  exact EPARateScalerFocus.cherry_product_bound s u v z p K hn hs ord rare

theorem cherry_log_bound {Site J X : Type*} [Fintype Site] [Fintype X]
    (s : Site → Finset J) (u v : Site → J → Fin 4) (z : Site → X → J → Fin 4)
    (p : Site → X → Fin 4 → Fin 4 → ℝ) (K : Site → ℕ)
    (w : Site → X → ℝ) (L : Site → ℝ)
    (hn : ∀ i x a b, 0 ≤ p i x a b) (hs : ∀ i x a, ∑ b, p i x a b = 1)
    (ord : ∀ i j, j ∈ s i → u i j < v i j)
    (rare : ∀ i (U : Finset (Fin 4 × Fin 4)), U.card ≤ 4 →
      K i ≤ ((s i).filter fun j => (u i j, v i j) ∉ U).card)
    (hw : ∀ i x, 0 ≤ w i x) (hw' : ∀ i, ∑ x, w i x ≤ 1)
    (hp : ∀ i, 0 < L i)
    (mix : ∀ i, L i ≤ ∑ x, w i x * ∏ j ∈ s i,
      p i x (z i x j) (u i j) * p i x (z i x j) (v i j)) :
    ∑ i, Real.log (L i) ≤ -((∑ i, (2 * (s i).card + K i) : ℕ) : ℝ) * Real.log 2 := by
  exact EPARateScalerFocus.cherry_log_bound s u v z p K w L hn hs ord rare hw hw' hp mix

theorem synthetic_score_exclusion (bits : ℕ) (exactScore reported : ℝ)
    (exposure : 26412 ≤ bits)
    (certificate : exactScore ≤ -(bits : ℝ) * Real.log 2)
    (reading : -17103 ≤ reported) :
    exactScore + 1200 < reported := by
  exact EPARateScalerFocus.synthetic_score_exclusion bits exactScore reported exposure certificate reading

theorem missing_split_increment {α : Type*} [DecidableEq α]
    (T B : Finset (Finset α)) (s t : Finset α) (hs : s ∈ T) (ht : t ∈ B) :
    (insertion T s \ insertion B t).card =
      (T \ B).card + (if s = t then 0 else 1) + (separating T B s t).card := by
  exact EPARateScalerFocus.missing_split_increment T B s t hs ht

theorem placement_loss_bound {α : Type*} [DecidableEq α]
    (target : Finset (Finset α × Bool)) (B : Finset (Finset α)) (best chosen : Finset α) (hb : best ∈ B) (hc : chosen ∈ B) :
    ((insertion B best) \ insertion B chosen).card =
      (if best = chosen then 0 else 1) + (separating B B best chosen).card ∧
    (target \ insertion B chosen).card ≤ (target \ insertion B best).card +
      (if best = chosen then 0 else 1) + (separating B B best chosen).card := by
  exact EPARateScalerFocus.placement_loss_bound target B best chosen hb hc

theorem placement_margin {α : Type*} [DecidableEq α]
    (target : Finset (Finset α × Bool)) (B : Finset (Finset α))
    (best chosen : Finset α) (hb : best ∈ B) (hc : chosen ∈ B)
    (f g : Finset α → ℝ) (E : ℝ) (r : ℕ)
    (err : ∀ e ∈ B, |g e - f e| ≤ E)
    (margin : ∀ e ∈ B, r < (insertion B best \ insertion B e).card → 2 * E < f best - f e)
    (winner : ∀ e ∈ B, g e ≤ g chosen) :
    (target \ insertion B chosen).card ≤ (target \ insertion B best).card + r := by
  exact EPARateScalerFocus.placement_margin target B best chosen hb hc f g E r err margin winner

end EPARateScalerFocusChallenge
