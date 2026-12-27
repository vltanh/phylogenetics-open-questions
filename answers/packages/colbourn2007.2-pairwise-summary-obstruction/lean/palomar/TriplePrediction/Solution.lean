import TriplePrediction.Main

namespace TriplePredictionChallenge
open TriplePrediction

theorem uniform_pair_distances (t : ℕ) (ht : 0<t) :
    Optimum 4 t .pair xyWords (pairEnd 4 t) (3*(t:ℤ)) ∧
    Optimum 4 t .pair xgWords (pairEnd 4 t) (2*(t:ℤ)) ∧
    Optimum 4 t .pair xbWords (pairEnd 4 t) (2*(t:ℤ)) ∧
    Optimum 4 t .pair ygWords (pairEnd 4 t) (2*(t:ℤ)) ∧
    Optimum 4 t .pair ybWords (pairEnd 4 t) (2*(t:ℤ)) := by
  exact TriplePrediction.uniform_pair_distances t ht

theorem uniform_triple_costs (t : ℕ) (ht : 0<t) :
    Optimum 4 t .triple goodWords (full 4 t) (7*(t:ℤ)) ∧
    Optimum 4 t .triple badWords (full 4 t) (8*(t:ℤ)) := by
  exact TriplePrediction.uniform_triple_costs t ht

theorem certificate_sound (n t : ℕ) (mode : Mode) (w : Words) (V : Point→ℤ)
    (hn : 0<n) (ht : 0<t) (hV : Certified n mode w V)
    {p q : Point} {v : ℤ} (h : Trace n t mode w p q v) :
    potential n t V q - potential n t V p ≤ v := by
  exact TriplePrediction.certificate_sound n t mode w V hn ht hV h

theorem stretch_witness (n t : ℕ) (mode : Mode) (w : Words)
    (p : Point) (ms : List Mask) (ht : 0<t) (hs : safe n p ms = true) :
    Trace n t mode w (scale t p) (scale t (finish p ms))
      ((t:ℤ)*score mode w p ms) := by
  exact TriplePrediction.stretch_witness n t mode w p ms ht hs

theorem rounded_closed (n t c u r : ℕ) (ht : 0<t) (hc : c<n)
    (hu : u≤t) (hr : r<t) :
    rounded n t (c*t+u) r = c + if r<u then 1 else 0 := by
  exact TriplePrediction.rounded_closed n t c u r ht hc hu hr

theorem potential_cell (n t : ℕ) (V : Point→ℤ) (c r : Point) (o : Order)
    (ht : 0<t) (hc : c.x<n ∧ c.y<n ∧ c.z<n)
    (hr : r.x≤t ∧ r.y≤t ∧ r.z≤t) (hs : sorted o r) :
    potential n t V ⟨c.x*t+r.x,c.y*t+r.y,c.z*t+r.z⟩ = affine V c r t o := by
  exact TriplePrediction.potential_cell n t V c r o ht hc hr hs

theorem optimal_edit_count_profiles :
    minHistoryCost X Y = 3 ∧ minHistoryCost X G = 2 ∧
    minHistoryCost X B = 2 ∧ minHistoryCost Y G = 2 ∧ minHistoryCost Y B = 2 ∧
    optimalSummaries X Y =
      (⟨3,0,0⟩ ::ₘ Multiset.replicate 5 ⟨1,1,1⟩) ∧
    optimalSummaries X G = {⟨2,0,0⟩} ∧
    optimalSummaries X B = {⟨2,0,0⟩} ∧
    optimalSummaries Y G = {⟨0,1,1⟩} ∧
    optimalSummaries Y B = {⟨0,1,1⟩} := by
  exact TriplePrediction.optimal_edit_count_profiles 

theorem histories_complete {xs ys : List Bool} (h : PairHistory xs ys) :
    h ∈ histories xs ys := by
  exact TriplePrediction.histories_complete h

theorem histories_nodup (xs ys : List Bool) : (histories xs ys).Nodup := by
  exact TriplePrediction.histories_nodup xs ys

theorem additive_prediction_bound (t : ℕ) (q : ℝ) :
    (t:ℝ)/2 ≤ max (abs (q-7*(t:ℝ))) (abs (q-8*(t:ℝ))) := by
  exact TriplePrediction.additive_prediction_bound t q

theorem interval_width (t : ℕ) (lo hi : ℝ) (hl : lo≤7*(t:ℝ))
    (hh : 8*(t:ℝ)≤hi) : (t:ℝ)≤hi-lo := by
  exact TriplePrediction.interval_width t lo hi hl hh

theorem no_distance_classifier (t : ℕ) (f : ℕ×ℕ×ℕ → Bool) :
    ¬(f (3*t,2*t,2*t)=false ∧ f (3*t,2*t,2*t)=true) := by
  exact TriplePrediction.no_distance_classifier t f

end TriplePredictionChallenge
