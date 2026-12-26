import DistanceLGT.Sharp

open DistanceLGT Filter
open scoped Topology

namespace DistanceLGTChallenge

theorem probability_decoding : ∀ (g h : ℝ),
    let p := probabilitiesFromGaps g h
    p 0+p 1+p 2 = 1 ∧ p 0-p 1 = g ∧ p 0-p 2 = h ∧ p 1-p 2 = h-g := @DistanceLGT.probability_decoding

theorem pect_literal_identity : ∀ (x y z : ℝ) (h : Vec 5) (p : Placement)
    (hp : distinct p),
    literalDrift (pectRate x y z) (pectLift h) p =
      pectLift (fun i => pectStep x y z h i - h i) p := @DistanceLGT.pect_literal_identity

theorem fork_literal_identity : ∀ (x y z : ℝ) (h : Vec 2) (p : Placement)
    (hp : distinct p),
    literalDrift (forkRate x y z) (forkLift h) p =
      forkLift (fun i => forkStep x y z h i - h i) p := @DistanceLGT.fork_literal_identity

theorem pect_cone_identities : ∀ (a b c : ℝ) (h : Vec 5) (hr : h 3 = h 2 + h 4),
    let k := pectStep a b c h
    k 1 - k 0 = (1-(2*a+2*b+6*c))*(h 1-h 0) + 2*(b-c)*h 0 +
      (2*b+c)*h 2 + (b-c)*h 4 + 2*(b-c) ∧
    k 1 + k 4 - k 2 = (1-5*(b+c))*(h 1+h 4-h 2) + 3*b*h 4 +
      3*c*h 0 + 2*(a-b)*(1-h 1) ∧
    k 3 = k 2 + k 4 := @DistanceLGT.pect_cone_identities

theorem pect_step_cone : ∀ {a b c : ℝ} (hr : Rates a b c) {h : Vec 5}
    (hh : Box h) (hp : PectCone h),
    PectCone (pectStep a b c h) := @DistanceLGT.pect_step_cone

theorem pect_poisson_invariant : ∀ {a b c m : ℝ} (hr : Rates a b c) (hm : 0 ≤ m)
    {h : Vec 5} (hb : Box h) (hp : PectCone h),
    Box (poissonFlow m (pectStep a b c) h) ∧ PectCone (poissonFlow m (pectStep a b c) h) ∧
    Real.exp (-m)*h 0 ≤ poissonFlow m (pectStep a b c) h 0 ∧
    Real.exp (-m)*h 2 ≤ poissonFlow m (pectStep a b c) h 2 := @DistanceLGT.pect_poisson_invariant

theorem pect_run_invariant : ∀ (es : List Epoch) (he : ∀ e ∈ es, e.Valid)
    {h : Vec 5} (hb : Box h) (hp : PectCone h) (d : ℝ) (hu : d ≤ h 0) (hw : d ≤ h 2),
    Box (pectRun es h) ∧ PectCone (pectRun es h) ∧
    Real.exp (-mass es)*d ≤ pectRun es h 0 ∧ Real.exp (-mass es)*d ≤ pectRun es h 2 := @DistanceLGT.pect_run_invariant

theorem pect_schedule_positive : ∀ (es : List Epoch) (he : ∀ e ∈ es, e.Valid)
    {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1),
    let h := pectRun es (pectTerminal d)
    0 < h 0 ∧ 0 < h 1 ∧ 0 < h 2 ∧ 0 < h 3 := @DistanceLGT.pect_schedule_positive

theorem pect_limit_margin : ∀ (es : ℕ → List Epoch)
    (he : ∀ n e, e ∈ es n → e.Valid) {d B : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hB : ∀ n, mass (es n) ≤ B) (h : Vec 5)
    (hlim : ∀ i, Tendsto (fun n => pectRun (es n) (pectTerminal d) i) atTop (𝓝 (h i))),
    Real.exp (-B)*d ≤ h 0 ∧ Real.exp (-B)*d ≤ h 1 ∧
    Real.exp (-B)*d ≤ h 2 ∧ Real.exp (-B)*d ≤ h 3 := @DistanceLGT.pect_limit_margin

theorem pect_limit_positive : ∀ (es : ℕ → List Epoch)
    (he : ∀ n e, e ∈ es n → e.Valid) {d B : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hB : ∀ n, mass (es n) ≤ B) (h : Vec 5)
    (hlim : ∀ i, Tendsto (fun n => pectRun (es n) (pectTerminal d) i) atTop (𝓝 (h i))),
    0 < h 0 ∧ 0 < h 1 ∧ 0 < h 2 ∧ 0 < h 3 := @DistanceLGT.pect_limit_positive

theorem fork_step_safe : ∀ {a b c : ℝ} (hr : Rates a b c) (hbias : 3*c ≤ 2*b)
    {h : Vec 2} (hh : Box h) (hp : ForkSafe h),
    ForkSafe (forkStep a b c h) := @DistanceLGT.fork_step_safe

theorem fork_poisson_safe : ∀ {a b c m : ℝ} (hr : Rates a b c) (hbias : 3*c ≤ 2*b)
    (hm : 0 ≤ m) {h : Vec 2} (hb : Box h) (hp : ForkSafe h),
    Box (poissonFlow m (forkStep a b c) h) ∧ ForkSafe (poissonFlow m (forkStep a b c) h) ∧
    Real.exp (-m)*h 0 ≤ poissonFlow m (forkStep a b c) h 0 ∧
    Real.exp (-m)*h 1 ≤ poissonFlow m (forkStep a b c) h 1 := @DistanceLGT.fork_poisson_safe

theorem fork_run_safe : ∀ (es : List Epoch)
    (he : ∀ e ∈ es, e.Valid ∧ 3*e.z ≤ 2*e.y)
    {h : Vec 2} (hb : Box h) (hp : ForkSafe h) (d : ℝ) (hu : d ≤ h 0) (hv : d ≤ h 1),
    Box (forkRun es h) ∧ ForkSafe (forkRun es h) ∧
    Real.exp (-mass es)*d ≤ forkRun es h 0 ∧ Real.exp (-mass es)*d ≤ forkRun es h 1 := @DistanceLGT.fork_run_safe

theorem fork_schedule_positive : ∀ (es : List Epoch)
    (he : ∀ e ∈ es, e.Valid ∧ 3*e.z ≤ 2*e.y)
    {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1),
    0 < forkRun es (forkTerminal d) 0 ∧ 0 < forkRun es (forkTerminal d) 1 := @DistanceLGT.fork_schedule_positive

theorem fork_limit_margin : ∀ (es : ℕ → List Epoch)
    (he : ∀ n e, e ∈ es n → e.Valid ∧ 3*e.z ≤ 2*e.y)
    {d B : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hB : ∀ n, mass (es n) ≤ B)
    (h : Vec 2)
    (hlim : ∀ i, Tendsto (fun n => forkRun (es n) (forkTerminal d) i) atTop (𝓝 (h i))),
    Real.exp (-B)*d ≤ h 0 ∧ Real.exp (-B)*d ≤ h 1 := @DistanceLGT.fork_limit_margin

theorem fork_limit_positive : ∀ (es : ℕ → List Epoch)
    (he : ∀ n e, e ∈ es n → e.Valid ∧ 3*e.z ≤ 2*e.y)
    {d B : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hB : ∀ n, mass (es n) ≤ B)
    (h : Vec 2)
    (hlim : ∀ i, Tendsto (fun n => forkRun (es n) (forkTerminal d) i) atTop (𝓝 (h i))),
    0 < h 0 ∧ 0 < h 1 := @DistanceLGT.fork_limit_positive

theorem fork_run_invariant : ∀ (es : List Epoch) (he : ∀ e ∈ es, e.Valid)
    {h : Vec 2} (hb : Box h) (hp : ForkCone h) (d : ℝ) (hu : d ≤ h 0),
    Box (forkRun es h) ∧ ForkCone (forkRun es h) ∧
    Real.exp (-mass es)*d ≤ forkRun es h 0 := @DistanceLGT.fork_run_invariant

theorem fork_early_positive : ∀ (es : List Epoch) (he : ∀ e ∈ es, e.Valid)
    {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1),
    0 < forkRun es (forkTerminal d) 0 := @DistanceLGT.fork_early_positive

theorem fork_early_limit_positive : ∀ (es : ℕ → List Epoch)
    (he : ∀ n e, e ∈ es n → e.Valid) {d B : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hB : ∀ n, mass (es n) ≤ B) (u : ℝ)
    (hlim : Tendsto (fun n => forkRun (es n) (forkTerminal d) 0) atTop (𝓝 u)),
    0 < u := @DistanceLGT.fork_early_limit_positive

theorem equal_fork_closed_form : ∀ {c R t d : ℝ} (hc : 1 ≤ c) (hR : 0 < R)
    (ht : 0 ≤ t),
    poissonFlow (R*t) (forkStep (c/R) (c/R) (1/R)) (forkTerminal d) =
      ![forkEarly c t d,forkLate c t d] := @DistanceLGT.equal_fork_closed_form

theorem fork_threshold_classification : ∀ (c t d : ℝ),
    (0 < forkLate c t d ↔ forkThreshold c t < d) ∧
    (forkLate c t d = 0 ↔ forkThreshold c t = d) ∧
    (forkLate c t d < 0 ↔ d < forkThreshold c t) := @DistanceLGT.fork_threshold_classification

theorem fork_ratio_sharp : ∀ {c : ℝ} (hc : 1 ≤ c) (hc15 : c < 3/2),
    ∃ t d : ℝ, 0 < t ∧ 0 < d ∧ d < 1 ∧ forkLate c t d < 0 := @DistanceLGT.fork_ratio_sharp

theorem gap_realizable : ∀ {d : ℝ} (hd : 0 < d) (hd1 : d < 1),
    ∃ t : ℝ, 0 < t ∧ Real.exp (-6*t) = d := @DistanceLGT.gap_realizable

theorem exponential_rate_ratio : ∀ (lambda beta near far t : ℝ),
    lambda * Real.exp (-beta*(2*(near-t))) =
      Real.exp (2*beta*(far-near)) * (lambda * Real.exp (-beta*(2*(far-t)))) := @DistanceLGT.exponential_rate_ratio

theorem exponential_bias : ∀ {lambda beta near far t : ℝ} (hl : 0 ≤ lambda)
    (hb : Real.log (3/2) ≤ 2*beta*(far-near)),
    3*(lambda*Real.exp (-beta*(2*(far-t)))) ≤
      2*(lambda*Real.exp (-beta*(2*(near-t)))) := @DistanceLGT.exponential_bias

theorem exponential_rate_order : ∀ {lambda beta t1 t2 t3 t : ℝ}
    (hl : 0 ≤ lambda) (hb : 0 ≤ beta) (h12 : t1 ≤ t2) (h23 : t2 ≤ t3),
    let x := lambda*Real.exp (-beta*(2*(t1-t)))
    let y := lambda*Real.exp (-beta*(2*(t2-t)))
    let z := lambda*Real.exp (-beta*(2*(t3-t)))
    0 ≤ z ∧ z ≤ y ∧ y ≤ x := @DistanceLGT.exponential_rate_order

end DistanceLGTChallenge
