/- Standalone statements. Intentional proof holes occur only in this file. -/
import Mathlib

/-! Definitions shared by the paper and the standalone Palomar challenge. -/
namespace DistanceLGT

abbrev Vec (n : ℕ) := Fin n → ℝ

def Box {n : ℕ} (h : Vec n) : Prop := ∀ i, |h i| ≤ 1

def Rates (a b c : ℝ) : Prop :=
  0 ≤ c ∧ c ≤ b ∧ b ≤ a ∧ 2 * a + 4 * b + 6 * c ≤ 1

def pectStep (a b c : ℝ) (h : Vec 5) : Vec 5 :=
  ![(1 - (2*a + 4*b + 3*c))*h 0 + c*(h 4 + h 1 - h 2) + 2*(a-b),
    (1 - (2*a + 2*b + 5*c))*h 1 + c*h 0 + b*(h 3 + h 2) + 2*(a-c),
    (1 - (3*b + 5*c))*h 2 - c*h 0 + b*h 1 + 2*(b-c),
    (1 - (3*b + 5*c))*h 3 + b*h 1 + 2*(b-c),
    (1 - (3*b + 5*c))*h 4 + c*h 0]

def PectCone (h : Vec 5) : Prop :=
  0 ≤ h 0 ∧ 0 ≤ h 2 ∧ 0 ≤ h 4 ∧ 0 ≤ h 1 - h 0 ∧
  0 ≤ h 1 + h 4 - h 2 ∧ h 3 = h 2 + h 4

def pectTerminal (d : ℝ) : Vec 5 := ![1, 1, d, d, 0]

def forkStep (a b c : ℝ) (h : Vec 2) : Vec 2 :=
  ![(1 - (2*a + 6*c))*h 0 - c*h 1 + 2*(a-c),
    (1 - (2*b + 6*c))*h 1 - c*h 0 + 2*(b-c)]

def ForkCone (h : Vec 2) : Prop := 0 ≤ h 0 ∧ h 1 ≤ h 0
def ForkSafe (h : Vec 2) : Prop := ForkCone h ∧ 0 ≤ h 1
def forkTerminal (d : ℝ) : Vec 2 := ![1, d]

noncomputable def probabilitiesFromGaps (g h : ℝ) : Vec 3 :=
  ![(1+g+h)/3, (1-2*g+h)/3, (1+g-2*h)/3]

noncomputable def mix {n : ℕ} (w : ℕ → ℝ) (f : ℕ → Vec n) : Vec n :=
  fun i => ∑' k, w k * f k i

def ProbWeights (w : ℕ → ℝ) : Prop :=
  (∀ k, 0 ≤ w k) ∧ HasSum w 1

noncomputable def poisson (m : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-m) * (m ^ k / (k.factorial : ℝ))

noncomputable def poissonFlow {n : ℕ} (m : ℝ) (step : Vec n → Vec n)
    (h : Vec n) : Vec n :=
  mix (poisson m) (fun k => (step^[k]) h)

structure Epoch where
  x : ℝ
  y : ℝ
  z : ℝ
  duration : ℝ

def Epoch.Valid (e : Epoch) : Prop :=
  0 ≤ e.z ∧ e.z ≤ e.y ∧ e.y ≤ e.x ∧ 0 ≤ e.duration

def Epoch.scale (e : Epoch) : ℝ := 2*e.x + 4*e.y + 6*e.z + 1
def Epoch.mass (e : Epoch) : ℝ := e.scale * e.duration

noncomputable def pectEpoch (e : Epoch) (h : Vec 5) : Vec 5 :=
  poissonFlow e.mass (pectStep (e.x/e.scale) (e.y/e.scale) (e.z/e.scale)) h

noncomputable def forkEpoch (e : Epoch) (h : Vec 2) : Vec 2 :=
  poissonFlow e.mass (forkStep (e.x/e.scale) (e.y/e.scale) (e.z/e.scale)) h

noncomputable def pectRun : List Epoch → Vec 5 → Vec 5
  | [], h => h
  | e :: es, h => pectRun es (pectEpoch e h)

noncomputable def forkRun : List Epoch → Vec 2 → Vec 2
  | [], h => h
  | e :: es, h => forkRun es (forkEpoch e h)

def mass (es : List Epoch) : ℝ := (es.map Epoch.mass).sum

/- Literal three-lineage placements, before the first pair has coalesced. -/
abbrev Placement := Fin 4 × Fin 4 × Fin 4

def distinct (p : Placement) : Prop :=
  p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2

def atPos (p : Placement) : Fin 3 → Fin 4 := ![p.1, p.2.1, p.2.2]

def replacePos (p : Placement) (i : Fin 3) (v : Fin 4) : Placement :=
  if i = 0 then (v,p.2.1,p.2.2)
  else if i = 1 then (p.1,v,p.2.2) else (p.1,p.2.1,v)

def pairPayoff (i j : Fin 3) : ℝ :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1
  else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then -1 else 0

def jumpValue (h : Placement → ℝ) (p : Placement) (i : Fin 3) (donor : Fin 4) : ℝ :=
  if donor = atPos p i then h p else
  if donor = atPos p 0 then pairPayoff i 0 else
  if donor = atPos p 1 then pairPayoff i 1 else
  if donor = atPos p 2 then pairPayoff i 2 else h (replacePos p i donor)

def pectRate (x y z : ℝ) (i j : Fin 4) : ℝ :=
  if i = j then 0 else
  if i < 2 ∧ j < 2 then x else
  if i < 3 ∧ j < 3 then y else z

def forkRate (x y z : ℝ) (i j : Fin 4) : ℝ :=
  if i = j then 0 else
  if i < 2 ∧ j < 2 then x else
  if 2 ≤ i ∧ 2 ≤ j then y else z

def literalDrift (rate : Fin 4 → Fin 4 → ℝ) (h : Placement → ℝ) (p : Placement) : ℝ :=
  ∑ i : Fin 3, ∑ donor : Fin 4,
    rate donor (atPos p i) * (jumpValue h p i donor - h p)

def pectLift (h : Vec 5) (p : Placement) : ℝ :=
  if (p = (0,1,2) ∨ p = (1,0,2)) then h 0 else
  if (p = (0,2,1) ∨ p = (1,2,0)) then -h 0 else
  if (p = (0,1,3) ∨ p = (1,0,3)) then h 1 else
  if (p = (0,3,1) ∨ p = (1,3,0)) then -h 1 else
  if (p = (0,2,3) ∨ p = (1,2,3)) then h 2 else
  if (p = (0,3,2) ∨ p = (1,3,2)) then -h 2 else
  if (p = (2,0,3) ∨ p = (2,1,3)) then h 3 else
  if (p = (2,3,0) ∨ p = (2,3,1)) then -h 3 else
  if (p = (3,0,2) ∨ p = (3,1,2)) then h 4 else
  if (p = (3,2,0) ∨ p = (3,2,1)) then -h 4 else 0

def forkLift (h : Vec 2) : Placement → ℝ :=
  pectLift ![h 0, h 0, 0, -h 1, -h 1]

/- Closed form for one equal-near-rate fork epoch, with cross-rate one. -/
noncomputable def forkLate (c t d : ℝ) : ℝ :=
  (4*(c-1)/(2*c+7) + (1+d-4*(c-1)/(2*c+7))*Real.exp (-(2*c+7)*t)
    - (1-d)*Real.exp (-(2*c+5)*t))/2

noncomputable def forkEarly (c t d : ℝ) : ℝ :=
  (4*(c-1)/(2*c+7) + (1+d-4*(c-1)/(2*c+7))*Real.exp (-(2*c+7)*t)
    + (1-d)*Real.exp (-(2*c+5)*t))/2

noncomputable def forkThreshold (c t : ℝ) : ℝ :=
  (Real.exp (-(2*c+5)*t) - 4*(c-1)/(2*c+7)
    - (1-4*(c-1)/(2*c+7))*Real.exp (-(2*c+7)*t)) /
    (Real.exp (-(2*c+7)*t) + Real.exp (-(2*c+5)*t))

end DistanceLGT

open DistanceLGT Filter
open scoped Topology

namespace DistanceLGTChallenge

theorem probability_decoding : ∀ (g h : ℝ),
    let p := probabilitiesFromGaps g h
    p 0+p 1+p 2 = 1 ∧ p 0-p 1 = g ∧ p 0-p 2 = h ∧ p 1-p 2 = h-g := by
  sorry

theorem pect_literal_identity : ∀ (x y z : ℝ) (h : Vec 5) (p : Placement)
    (hp : distinct p),
    literalDrift (pectRate x y z) (pectLift h) p =
      pectLift (fun i => pectStep x y z h i - h i) p := by
  sorry

theorem fork_literal_identity : ∀ (x y z : ℝ) (h : Vec 2) (p : Placement)
    (hp : distinct p),
    literalDrift (forkRate x y z) (forkLift h) p =
      forkLift (fun i => forkStep x y z h i - h i) p := by
  sorry

theorem pect_cone_identities : ∀ (a b c : ℝ) (h : Vec 5) (hr : h 3 = h 2 + h 4),
    let k := pectStep a b c h
    k 1 - k 0 = (1-(2*a+2*b+6*c))*(h 1-h 0) + 2*(b-c)*h 0 +
      (2*b+c)*h 2 + (b-c)*h 4 + 2*(b-c) ∧
    k 1 + k 4 - k 2 = (1-5*(b+c))*(h 1+h 4-h 2) + 3*b*h 4 +
      3*c*h 0 + 2*(a-b)*(1-h 1) ∧
    k 3 = k 2 + k 4 := by
  sorry

theorem pect_step_cone : ∀ {a b c : ℝ} (hr : Rates a b c) {h : Vec 5}
    (hh : Box h) (hp : PectCone h),
    PectCone (pectStep a b c h) := by
  sorry

theorem pect_poisson_invariant : ∀ {a b c m : ℝ} (hr : Rates a b c) (hm : 0 ≤ m)
    {h : Vec 5} (hb : Box h) (hp : PectCone h),
    Box (poissonFlow m (pectStep a b c) h) ∧ PectCone (poissonFlow m (pectStep a b c) h) ∧
    Real.exp (-m)*h 0 ≤ poissonFlow m (pectStep a b c) h 0 ∧
    Real.exp (-m)*h 2 ≤ poissonFlow m (pectStep a b c) h 2 := by
  sorry

theorem pect_run_invariant : ∀ (es : List Epoch) (he : ∀ e ∈ es, e.Valid)
    {h : Vec 5} (hb : Box h) (hp : PectCone h) (d : ℝ) (hu : d ≤ h 0) (hw : d ≤ h 2),
    Box (pectRun es h) ∧ PectCone (pectRun es h) ∧
    Real.exp (-mass es)*d ≤ pectRun es h 0 ∧ Real.exp (-mass es)*d ≤ pectRun es h 2 := by
  sorry

theorem pect_schedule_positive : ∀ (es : List Epoch) (he : ∀ e ∈ es, e.Valid)
    {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1),
    let h := pectRun es (pectTerminal d)
    0 < h 0 ∧ 0 < h 1 ∧ 0 < h 2 ∧ 0 < h 3 := by
  sorry

theorem pect_limit_margin : ∀ (es : ℕ → List Epoch)
    (he : ∀ n e, e ∈ es n → e.Valid) {d B : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hB : ∀ n, mass (es n) ≤ B) (h : Vec 5)
    (hlim : ∀ i, Tendsto (fun n => pectRun (es n) (pectTerminal d) i) atTop (𝓝 (h i))),
    Real.exp (-B)*d ≤ h 0 ∧ Real.exp (-B)*d ≤ h 1 ∧
    Real.exp (-B)*d ≤ h 2 ∧ Real.exp (-B)*d ≤ h 3 := by
  sorry

theorem pect_limit_positive : ∀ (es : ℕ → List Epoch)
    (he : ∀ n e, e ∈ es n → e.Valid) {d B : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hB : ∀ n, mass (es n) ≤ B) (h : Vec 5)
    (hlim : ∀ i, Tendsto (fun n => pectRun (es n) (pectTerminal d) i) atTop (𝓝 (h i))),
    0 < h 0 ∧ 0 < h 1 ∧ 0 < h 2 ∧ 0 < h 3 := by
  sorry

theorem fork_step_safe : ∀ {a b c : ℝ} (hr : Rates a b c) (hbias : 3*c ≤ 2*b)
    {h : Vec 2} (hh : Box h) (hp : ForkSafe h),
    ForkSafe (forkStep a b c h) := by
  sorry

theorem fork_poisson_safe : ∀ {a b c m : ℝ} (hr : Rates a b c) (hbias : 3*c ≤ 2*b)
    (hm : 0 ≤ m) {h : Vec 2} (hb : Box h) (hp : ForkSafe h),
    Box (poissonFlow m (forkStep a b c) h) ∧ ForkSafe (poissonFlow m (forkStep a b c) h) ∧
    Real.exp (-m)*h 0 ≤ poissonFlow m (forkStep a b c) h 0 ∧
    Real.exp (-m)*h 1 ≤ poissonFlow m (forkStep a b c) h 1 := by
  sorry

theorem fork_run_safe : ∀ (es : List Epoch)
    (he : ∀ e ∈ es, e.Valid ∧ 3*e.z ≤ 2*e.y)
    {h : Vec 2} (hb : Box h) (hp : ForkSafe h) (d : ℝ) (hu : d ≤ h 0) (hv : d ≤ h 1),
    Box (forkRun es h) ∧ ForkSafe (forkRun es h) ∧
    Real.exp (-mass es)*d ≤ forkRun es h 0 ∧ Real.exp (-mass es)*d ≤ forkRun es h 1 := by
  sorry

theorem fork_schedule_positive : ∀ (es : List Epoch)
    (he : ∀ e ∈ es, e.Valid ∧ 3*e.z ≤ 2*e.y)
    {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1),
    0 < forkRun es (forkTerminal d) 0 ∧ 0 < forkRun es (forkTerminal d) 1 := by
  sorry

theorem fork_limit_margin : ∀ (es : ℕ → List Epoch)
    (he : ∀ n e, e ∈ es n → e.Valid ∧ 3*e.z ≤ 2*e.y)
    {d B : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hB : ∀ n, mass (es n) ≤ B)
    (h : Vec 2)
    (hlim : ∀ i, Tendsto (fun n => forkRun (es n) (forkTerminal d) i) atTop (𝓝 (h i))),
    Real.exp (-B)*d ≤ h 0 ∧ Real.exp (-B)*d ≤ h 1 := by
  sorry

theorem fork_limit_positive : ∀ (es : ℕ → List Epoch)
    (he : ∀ n e, e ∈ es n → e.Valid ∧ 3*e.z ≤ 2*e.y)
    {d B : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hB : ∀ n, mass (es n) ≤ B)
    (h : Vec 2)
    (hlim : ∀ i, Tendsto (fun n => forkRun (es n) (forkTerminal d) i) atTop (𝓝 (h i))),
    0 < h 0 ∧ 0 < h 1 := by
  sorry

theorem fork_run_invariant : ∀ (es : List Epoch) (he : ∀ e ∈ es, e.Valid)
    {h : Vec 2} (hb : Box h) (hp : ForkCone h) (d : ℝ) (hu : d ≤ h 0),
    Box (forkRun es h) ∧ ForkCone (forkRun es h) ∧
    Real.exp (-mass es)*d ≤ forkRun es h 0 := by
  sorry

theorem fork_early_positive : ∀ (es : List Epoch) (he : ∀ e ∈ es, e.Valid)
    {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1),
    0 < forkRun es (forkTerminal d) 0 := by
  sorry

theorem fork_early_limit_positive : ∀ (es : ℕ → List Epoch)
    (he : ∀ n e, e ∈ es n → e.Valid) {d B : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hB : ∀ n, mass (es n) ≤ B) (u : ℝ)
    (hlim : Tendsto (fun n => forkRun (es n) (forkTerminal d) 0) atTop (𝓝 u)),
    0 < u := by
  sorry

theorem equal_fork_closed_form : ∀ {c R t d : ℝ} (hc : 1 ≤ c) (hR : 0 < R)
    (ht : 0 ≤ t),
    poissonFlow (R*t) (forkStep (c/R) (c/R) (1/R)) (forkTerminal d) =
      ![forkEarly c t d,forkLate c t d] := by
  sorry

theorem fork_threshold_classification : ∀ (c t d : ℝ),
    (0 < forkLate c t d ↔ forkThreshold c t < d) ∧
    (forkLate c t d = 0 ↔ forkThreshold c t = d) ∧
    (forkLate c t d < 0 ↔ d < forkThreshold c t) := by
  sorry

theorem fork_ratio_sharp : ∀ {c : ℝ} (hc : 1 ≤ c) (hc15 : c < 3/2),
    ∃ t d : ℝ, 0 < t ∧ 0 < d ∧ d < 1 ∧ forkLate c t d < 0 := by
  sorry

theorem gap_realizable : ∀ {d : ℝ} (hd : 0 < d) (hd1 : d < 1),
    ∃ t : ℝ, 0 < t ∧ Real.exp (-6*t) = d := by
  sorry

theorem exponential_rate_ratio : ∀ (lambda beta near far t : ℝ),
    lambda * Real.exp (-beta*(2*(near-t))) =
      Real.exp (2*beta*(far-near)) * (lambda * Real.exp (-beta*(2*(far-t)))) := by
  sorry

theorem exponential_bias : ∀ {lambda beta near far t : ℝ} (hl : 0 ≤ lambda)
    (hb : Real.log (3/2) ≤ 2*beta*(far-near)),
    3*(lambda*Real.exp (-beta*(2*(far-t)))) ≤
      2*(lambda*Real.exp (-beta*(2*(near-t)))) := by
  sorry

theorem exponential_rate_order : ∀ {lambda beta t1 t2 t3 t : ℝ}
    (hl : 0 ≤ lambda) (hb : 0 ≤ beta) (h12 : t1 ≤ t2) (h23 : t2 ≤ t3),
    let x := lambda*Real.exp (-beta*(2*(t1-t)))
    let y := lambda*Real.exp (-beta*(2*(t2-t)))
    let z := lambda*Real.exp (-beta*(2*(t3-t)))
    0 ≤ z ∧ z ≤ y ∧ y ≤ x := by
  sorry

end DistanceLGTChallenge
