import Mathlib

noncomputable section
open scoped BigOperators
open Filter Topology

namespace TN93Mixture

abbrev State := Fin 4
abbrev Leaf := Fin 4
abbrev Quartet := Fin 3
abbrev Pattern := State × State × State × State
abbrev Law := Pattern → ℝ

/-- State order is A,G,C,T. -/
def stationary (π : State → ℝ) : Prop :=
  (∀ i, 0 < π i) ∧ ∑ i : State, π i = 1

def massR (π : State → ℝ) : ℝ := π 0 + π 1
def massY (π : State → ℝ) : ℝ := π 2 + π 3

structure Edge where
  h : ℝ
  r : ℝ
  y : ℝ

/-- Sufficient spectral inequalities for a nonnegative stochastic kernel. -/
def admissible (π : State → ℝ) (e : Edge) : Prop :=
  0 ≤ e.h ∧ e.h ≤ 1 ∧ 0 ≤ e.r ∧ e.r ≤ massR π + massY π * e.h ∧
  0 ≤ e.y ∧ e.y ≤ massY π + massR π * e.h

def strictEdge (π : State → ℝ) (e : Edge) : Prop :=
  admissible π e ∧ e.h < 1 ∧ 0 < e.r ∧ 0 < e.y

/-- Standard positive-rate TN93 eigenvalue parametrization. -/
def tn93Edge (π : State → ℝ) (αR αY β t : ℝ) : Edge where
  h := Real.exp (-β * t)
  r := Real.exp (-(αR * massR π + β * massY π) * t)
  y := Real.exp (-(αY * massY π + β * massR π) * t)

/-- Explicit TN93 transition formula; no expectation identities are assumed. -/
def kernel (π : State → ℝ) (e : Edge) (i j : State) : ℝ :=
  if i.val < 2 then
    if j.val < 2 then
      π j / massR π * (massR π + massY π * e.h) +
        e.r * ((if i = j then 1 else 0) - π j / massR π)
    else (1 - e.h) * π j
  else
    if j.val < 2 then (1 - e.h) * π j
    else
      π j / massY π * (massY π + massR π * e.h) +
        e.y * ((if i = j then 1 else 0) - π j / massY π)

def u (π : State → ℝ) : State → ℝ := ![1 / π 0, -(1 / π 1), 0, 0]
def v (π : State → ℝ) : State → ℝ := ![0, 0, 1 / π 2, -(1 / π 3)]
def normU (π : State → ℝ) : ℝ := 1 / π 0 + 1 / π 1
def normV (π : State → ℝ) : ℝ := 1 / π 2 + 1 / π 3

def act (π : State → ℝ) (e : Edge) (w : State → ℝ) (i : State) : ℝ :=
  ∑ j : State, kernel π e i j * w j

def entry (p : Pattern) : Leaf → State := ![p.1, p.2.1, p.2.2.1, p.2.2.2]

def product (w : Leaf → State → ℝ) (p : Pattern) : ℝ :=
  w 0 p.1 * w 1 p.2.1 * w 2 p.2.2.1 * w 3 p.2.2.2

def expectation (P : Law) (w : Leaf → State → ℝ) : ℝ :=
  ∑ p : Pattern, P p * product w p

/-- Splits are 12|34,13|24,14|23. -/
def parent (q : Quartet) (i j : State) : Leaf → State :=
  ![![i, i, j, j], ![i, j, i, j], ![i, j, j, i]] q

def quartetProbability (π : State → ℝ) (e : Leaf → Edge) (b : Edge)
    (q : Quartet) (p : Pattern) : ℝ :=
  ∑ i : State, ∑ j : State,
    π i * kernel π b i j * product (fun l => kernel π (e l) (parent q i j l)) p

def contrasts (π : State → ℝ) (q : Quartet) : Leaf → State → ℝ :=
  ![![u π, u π, v π, v π], ![u π, v π, u π, v π],
    ![u π, v π, v π, u π]] q

def score (π : State → ℝ) (P : Law) (q : Quartet) : ℝ :=
  expectation P (contrasts π q)

def pendantFactor (e : Leaf → Edge) : Quartet → ℝ :=
  ![(e 0).r * (e 1).r * (e 2).y * (e 3).y,
    (e 0).r * (e 1).y * (e 2).r * (e 3).y,
    (e 0).r * (e 1).y * (e 2).y * (e 3).r]

def resolvingFactor (π : State → ℝ) (e : Leaf → Edge) (b : Edge) (q : Quartet) : ℝ :=
  pendantFactor e q * (1 - b.h) * normU π * normV π

def mixture {m : ℕ} (w : Fin m → ℝ) (P : Fin m → Law) : Law :=
  fun p => ∑ k : Fin m, w k * P k p

def mixingWeights {m : ℕ} (w : Fin m → ℝ) : Prop :=
  (∀ k, 0 ≤ w k) ∧ ∑ k : Fin m, w k = 1

def marginal (P : Law) (l : Leaf) (s : State) : ℝ :=
  ∑ p : Pattern, if entry p l = s then P p else 0

def pooledStationary (P : Law) (s : State) : ℝ :=
  (∑ l : Leaf, marginal P l s) / 4

def pluginScore (P : Law) (q : Quartet) : ℝ := score (pooledStationary P) P q

/-- For empirical frequencies from N sites, ε=1/(8N) gives one-half pseudocount per base. -/
def smoothedStationary (P : Law) (ε : ℝ) (s : State) : ℝ :=
  (pooledStationary P s + ε) / (1 + 4 * ε)

def smoothedScore (P : Law) (ε : ℝ) (q : Quartet) : ℝ :=
  score (smoothedStationary P ε) P q

end TN93Mixture
