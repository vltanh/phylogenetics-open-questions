module

public import LocusQuartets.Experiment
public import LocusQuartets.Windows

@[expose] public noncomputable section

namespace LocusQuartets

open Root Filter Topology

theorem Leading.menu {j k : ℕ} {f : ℝ → ℝ} (hf : Leading j f 0) (d : ℝ → Menu k) :
    Leading j (fun t => f t * (d t).run id) 0 :=
  hf.bounded _ (((k:ℝ)+1)^4) (fun t => (d t).bound)

theorem Leading.guard {j l k : ℕ} {f g : ℝ → ℝ} {a b : ℝ} (hf : Leading j f a)
    (c : ℝ) (hg : Leading l g b) (h : j < l) (d : ℝ → Menu k) :
    Leading j (fun t => guardClock c (g t) (f t) ((d t).run id)) a := by
  have h₀ := Nat.lt_of_le_of_lt (Nat.zero_le j) h
  simpa only [guardClock, one_mul, add_zero] using
    (hf.left ((hg.cmul (-c)).exp0 h₀)).add (((event_limit h₀ hg c).lower h).menu d)

namespace Rates

variable (p : Rates) (agg : Bool) (d : ℝ → Continuation) (q : Profile) (s : Split) (two : Bool)

theorem zero_cross :
    Leading 2 (fun t => p.zeroRow t (.transversal q s) (d t) id)
      (2*p.coal * p.u * sign s) := by
  have h := ((event_limit (by decide) p.first_leading (2*p.coal)).times (sign s)).guard
    p.clock ((Leading.power 3).cmul 2) (by decide) (fun t => (d t).zeroClock)
  simpa only [zeroRow,guardClock,fair_id,id_eq,mul_zero,zero_add,one_mul] using
    h.left p.no_proposals

theorem zero_sisters :
    Leading 1 (fun t => p.zeroRow t (.sisters two) (d t) id)
      (pairsIn two*p.coal) := by
  have h := (event_limit (by decide) Leading.time (pairsIn two*p.coal)).guard
    p.clock p.upper_leading (by decide) (fun t => (d t).zeroClock)
  simpa only [zeroRow,guardClock,fair_id,id_eq,mul_zero,zero_add,one_mul,mul_one] using
    h.left p.no_proposals

theorem early_cross :
    Leading 2 (fun t => p.earlyRow t agg (.transversal q s) (d t) id)
      (p.rate * p.u * (2*p.hit * (sign s * upperBias agg))) := by
  have h := (Leading.const (2*p.hit * (sign s * upperBias agg))).guard
    p.clock p.height_leading (by decide) (fun t => (d t).earlyClock)
  simpa only [earlyRow,shared_id,Menu.cycle_id,ite_true,mul_zero,add_zero] using
    (p.single_leading p.early_leading).right h

theorem early_sisters :
    Leading 1 (fun t => p.earlyRow t agg (.sisters two) (d t) id) 0 :=
  ((p.single_leading p.early_leading).lower (k:=1) (by decide)).menu
    (fun t => (d t).earlyClock)

theorem middle_cross :
    Leading 2 (fun t => p.middleRow t agg (.transversal q s) (d t) id) 0 := by
  have h := (Leading.zero 1).guard p.clock p.upper_leading (by decide)
    (fun t => (d t).longClock)
  simpa only [middleRow,Menu.cycle_id,mul_zero] using
    (p.single_leading p.middle_leading).mul h

theorem middle_sisters :
    Leading 1 (fun t => p.middleRow t agg (.sisters two) (d t) id)
      (p.rate * (pairsIn two * p.hit * sisterBias agg)) := by
  have h := (Leading.const (pairsIn two * p.hit * sisterBias agg)).guard
    p.clock p.height_leading (by decide) (fun t => (d t).longClock)
  simpa only [middleRow,shared_id,sign,Menu.cycle_id,Bool.false_eq_true,ite_false,
    one_mul,mul_zero,add_zero] using (p.single_leading p.middle_leading).right h

theorem fringe_small :
    Leading 2 (fun t => p.single t (p.fringe t) * (d t).fringe.run id) 0 :=
  (p.single_leading p.fringe_leading).menu (fun t => (d t).fringe)

theorem double_cross :
    Leading 2 (fun t => p.doubleRow t agg (.transversal q s) (d t) id)
      (p.rate^2 * (p.bothOrders * (q.preference * bias agg))) := by
  have h := (Leading.const (p.bothOrders * (q.preference * bias agg))).guard
    p.clock p.height_leading (by decide) (fun t => (d t).doubleClock)
  simpa only [doubleRow,Profile.pairSum_id,Menu.cycle_id,mul_zero,add_zero] using
    (p.both_leading.right h).add (p.elsewhere_leading.menu (fun t => (d t).outside))

theorem double_sisters :
    Leading 1 (fun t => p.doubleRow t agg (.sisters two) (d t) id) 0 :=
  (p.two_leading.lower (k:=1) (by decide)).menu (fun t => (d t).outside)

theorem tail_small : Leading 2 (fun t => p.tail t (d t)) 0 :=
  p.late_leading (fun t k => ((d t).later k).run id) (fun t k => ((d t).later k).bound)

theorem cross_leading :
    Leading 2 (fun t => p.contrast t agg (.transversal q s) (d t)) (p.crossTerm agg q s) := by
  have h := (((p.zero_cross d q s).add (((p.early_cross agg d q s).add
    (p.middle_cross agg d q s)).add (p.fringe_small d))).add
    (p.double_cross agg d q s)).add (p.tail_small d)
  simp only [add_zero, bothOrders_eq, hit] at h
  unfold Leading at *
  convert h.congr' (f₂ :=
      fun t => p.contrast t agg (.transversal q s) (d t) / t^2) ?_ using 2
  · unfold crossTerm
    field_simp [p.rate_pos.ne']
    ring
  · filter_upwards [time_pos, p.load_small] with t ht hs
    rw [p.contrast_eq t agg (d t) _ ht hs]

theorem sisters_leading :
    Leading 1 (fun t => p.contrast t agg (.sisters two) (d t)) (p.sistersTerm agg two) := by
  have h := (((p.zero_sisters d two).add (((p.early_sisters agg d two).add
    (p.middle_sisters agg d two)).add ((p.fringe_small d).lower (by decide)))).add
    (p.double_sisters agg d two)).add ((p.tail_small d).lower (by decide))
  simp only [add_zero,zero_add,hit] at h
  unfold Leading at *
  convert h.congr' (f₂ :=
      fun t => p.contrast t agg (.sisters two) (d t) / t^1) ?_ using 2
  · unfold sistersTerm
    field_simp [p.rate_pos.ne']
  · filter_upwards [time_pos, p.load_small] with t ht hs
    rw [p.contrast_eq t agg (d t) _ ht hs]

end Rates

end LocusQuartets
