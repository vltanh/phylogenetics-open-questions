import Mathlib

open scoped BigOperators

namespace QuartetAttraction

abbrev State := Fin 5 → ℝ
abbrev Moment := Fin 4 → ℝ
abbrev Counts := Fin 4 → ℕ

def exampleB : Counts := ![14, 3, 2, 1]

def cube : Set State := {v | ∀ i, v i ∈ Set.Icc 0 1}

noncomputable def transition (f : ℝ) (u v : Bool) : ℝ :=
  if u = v then (1 + f) / 2 else (1 - f) / 2

def patterns : Fin 4 → Fin 4 → Bool :=
  ![![false, false, false, false], ![true, true, false, false],
    ![true, false, true, false], ![false, true, true, false]]

noncomputable def directFolded (v : State) (i : Fin 4) : ℝ :=
  ∑ s : Bool, ∑ t : Bool, transition (v 4) s t *
    transition (v 0) s (patterns i 0) * transition (v 1) s (patterns i 1) *
    transition (v 2) t (patterns i 2) * transition (v 3) t (patterns i 3)

noncomputable def folded (v : State) : Moment :=
  let a := v 0
  let b := v 1
  let c := v 2
  let d := v 3
  let e := v 4
  let U := (1 + a*b)*(1 + c*d)
  let V := (1 - a*b)*(1 - c*d)
  let P := e*(a+b)*(c+d)
  let Q := e*(a-b)*(c-d)
  ![(U+P)/8, (U-P)/8, (V+Q)/8, (V-Q)/8]

noncomputable def likelihood (n : Counts) (v : State) : ℝ :=
  ∏ i, (folded v i) ^ n i

noncomputable def moments (v : State) : Moment :=
  let x := v 0 * v 1
  let y := v 2 * v 3
  ![x, y, v 4 * (v 0 + v 1) * (v 2 + v 3) / ((1 + x) * (1 + y)),
    v 4 * (v 0 - v 1) * (v 2 - v 3) / ((1 - x) * (1 - y))]

def sites (n : Counts) : ℕ := ∑ i, n i

def plus (n : Counts) : ℕ := n 0 + n 1
def minus (n : Counts) : ℕ := n 2 + n 3

noncomputable def factor (p q : ℕ) (x : ℝ) : ℝ := (1+x)^p * (1-x)^q

noncomputable def optimum (n : Counts) : Moment :=
  let x := ((plus n : ℝ) - (minus n : ℝ)) / (sites n : ℝ)
  ![x, x, ((n 0 : ℝ) - (n 1 : ℝ)) / (plus n : ℝ),
    ((n 2 : ℝ) - (n 3 : ℝ)) / (minus n : ℝ)]

noncomputable def diagonal (n : Counts) : ℝ :=
  ((n 0 : ℝ) + (n 2 : ℝ) - (n 1 : ℝ) - (n 3 : ℝ)) / (sites n : ℝ)

noncomputable def g (n : Counts) (x : ℝ) :=
  factor (plus n) (minus n) x / factor (plus n) (minus n) (optimum n 0)
noncomputable def j (n : Counts) (x : ℝ) :=
  factor (n 0) (n 1) x / factor (n 0) (n 1) (optimum n 2)
noncomputable def k (n : Counts) (x : ℝ) :=
  factor (n 2) (n 3) x / factor (n 2) (n 3) (optimum n 3)

noncomputable def barrier (n : Counts) := k n 0

noncomputable def maximum (n : Counts) : ℝ :=
  factor (plus n) (minus n) (optimum n 0)^2 *
    factor (n 0) (n 1) (optimum n 2) * factor (n 2) (n 3) (optimum n 3) /
      (8 : ℝ)^sites n

def Regime (n : Counts) : Prop :=
  (∀ i, 0 < n i) ∧
  1/2 < optimum n 0 ∧ optimum n 0 < 9/10 ∧
  0 < optimum n 3 ∧ optimum n 3 < optimum n 2 ∧ optimum n 2 < 3/4 ∧
  g n (1/2) < barrier n ∧ g n (9/10) < barrier n ∧
  j n (3/4) < barrier n ∧ j n (diagonal n) * k n (diagonal n) < barrier n

def momentZone (n : Counts) : Set Moment :=
  {u | u 0 ∈ Set.Ioo 0 1 ∧ u 1 ∈ Set.Ioo 0 1 ∧
    u 2 ∈ Set.Ioo (-1) 1 ∧ u 3 ∈ Set.Ioo (-1) 1 ∧
    barrier n < g n (u 0) * g n (u 1) * j n (u 2) * k n (u 3)}

def side (same : Bool) (v : State) : Prop :=
  if same then v 1 < v 0 ∧ v 3 < v 2 else v 0 < v 1 ∧ v 2 < v 3

def above (n : Counts) : Set State :=
  {v ∈ cube | barrier n * maximum n < likelihood n v}

def zone (n : Counts) (same : Bool) : Set State :=
  {v ∈ above n | side same v}

def ridge (n : Counts) (same : Bool) : Set State :=
  {v ∈ zone n same | likelihood n v = maximum n}

noncomputable def pairDiff (x u : ℝ) : ℝ :=
  Real.sqrt (4*x*u^2*(1-x)^2 / ((1+x)^2 - u^2*(1-x)^2))

noncomputable def chart (same : Bool) (p : Moment × ℝ) : State :=
  let (r, «λ») := p
  let q := Real.log (r 3 / r 2)
  let A := pairDiff (r 0) (Real.exp («λ» * q))
  let B := pairDiff (r 1) (Real.exp ((1-«λ») * q))
  let S := Real.sqrt (4*r 0 + A^2)
  let T := Real.sqrt (4*r 1 + B^2)
  let s : ℝ := if same then 1 else -1
  ![(S+s*A)/2, (S-s*A)/2, (T+s*B)/2, (T-s*B)/2, r 2*(1+r 0)*(1+r 1)/(S*T)]

noncomputable def allocation (v : State) : ℝ :=
  let r := moments v
  Real.log (|v 0-v 1| * (1+r 0) / ((v 0+v 1)*(1-r 0))) / Real.log (r 3 / r 2)

noncomputable def chartAdvance (n : Counts) (same : Bool) (w : ℝ) (v : State) : State :=
  chart same ((fun i => (1-w) * moments v i + w * optimum n i), allocation v)

noncomputable def likelihoodPartial (n : Counts) (v : State) (i : Fin 5) : ℝ :=
  (fderiv ℝ (likelihood n) v) (fun j => if i = j then 1 else 0)

noncomputable def projected (n : Counts) (step : ℝ) (v : State) : State :=
  fun i => min 1 (max 0 (v i + step * likelihoodPartial n v i))

def segment (v w : State) (t : ℝ) : State :=
  fun i => v i + t * (w i - v i)

def Joins (p q : State) (γ : ℝ → State) : Prop :=
  ContinuousOn γ (Set.Icc 0 1) ∧ γ 0 = p ∧ γ 1 = q ∧
  ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ cube

end QuartetAttraction
