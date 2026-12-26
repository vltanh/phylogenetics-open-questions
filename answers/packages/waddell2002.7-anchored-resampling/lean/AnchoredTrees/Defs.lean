import Mathlib

namespace AnchoredTrees

open scoped BigOperators

abbrev Mass (I : Type) := I → ℝ

noncomputable def normalize {I : Type} [Fintype I] (w : Mass I) : Mass I :=
  fun i => w i / ∑ u, w u

def probability {I : Type} [Fintype I] (p : Mass I) : Prop :=
  (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1

noncomputable def tv {I : Type} [Fintype I] (p q : Mass I) : ℝ :=
  (∑ i, |p i - q i|) / 2

noncomputable def scores {T J : Type} [Fintype J] (s : T → J → ℝ)
    (z : J → ℝ) (t : T) : ℝ :=
  ∑ j, z j * s t j

noncomputable def treePosterior {T J : Type} [Fintype T] [Fintype J]
    (a : Mass T) (s : T → J → ℝ) (z : J → ℝ) : Mass T :=
  normalize (fun t => a t * Real.exp (scores s z t))

noncomputable def upper {T J : Type} [Fintype J]
    (s : T → J → ℝ) (d : J → ℝ) : ℝ :=
  ∑ j, sSup (Set.range fun t => d j * s t j)

noncomputable def lower {T J : Type} [Fintype J]
    (s : T → J → ℝ) (d : J → ℝ) : ℝ :=
  ∑ j, sInf (Set.range fun t => d j * s t j)

noncomputable def width {T J : Type} [Fintype J]
    (s : T → J → ℝ) (d : J → ℝ) : ℝ :=
  upper s d - lower s d

noncomputable def accepted {T J : Type} [Fintype T] [Fintype J]
    (a : Mass T) (s : T → J → ℝ) (x c y : J → ℝ) : Mass T :=
  fun t => treePosterior a s (x + c) t *
    Real.exp (scores s (y - c) t - upper s (y - c))

noncomputable def cappedLaw {T : Type} [Fintype T]
    (a fallback : Mass T) (h : ℕ) : Mass T :=
  let fail := 1 - ∑ t, a t
  fun t => a t * (∑ j ∈ Finset.range h, fail ^ j) + fail ^ h * fallback t

noncomputable def futureLikelihood {T J : Type} {m : ℕ}
    (f : T → J → ℝ) (t : T) (w : Fin m → J) : ℝ :=
  ∏ i, f t (w i)

noncomputable def predictive {T Y : Type} [Fintype T]
    (p : Mass T) (conditional : T → Mass Y) : Mass Y :=
  fun y => ∑ t, p t * conditional t y

noncomputable def row {T Y : Type} [Fintype T]
    (p : Mass T) (conditional : T → Mass Y) (y : Y) : Mass T :=
  normalize (fun t => p t * conditional t y)

noncomputable def average {T Y : Type} [Fintype Y]
    (q : Mass Y) (rows : Y → Mass T) : Mass T :=
  fun t => ∑ y, q y * rows y t

noncomputable def rowDiameter {T Y : Type} [Fintype T] (rows : Y → Mass T) : ℝ :=
  sSup (Set.range fun yz : Y × Y => tv (rows yz.1) (rows yz.2))

noncomputable def columnWidth {T J : Type} [Fintype J]
    (s : T → J → ℝ) (d : J → ℝ) : ℝ :=
  ∑ j, |d j| * (sSup (Set.range fun t => s t j) - sInf (Set.range fun t => s t j))

noncomputable def tanhQuarter (z : ℝ) : ℝ :=
  (Real.exp (z / 2) - 1) / (Real.exp (z / 2) + 1)

def coupling {Y : Type} [Fintype Y] (q g : Mass Y) (C : Y → Y → ℝ) : Prop :=
  (∀ y z, 0 ≤ C y z) ∧ (∀ y, (∑ z, C y z) = q y) ∧
    ∀ z, (∑ y, C y z) = g z

-- Sum the two hidden endpoint states of the internal edge.
noncomputable def edge (v : ℝ) (u w : Bool) : ℝ :=
  (1 + (if u = w then v else -v)) / 2

noncomputable def quartet (second : Bool) (v : ℝ) (pattern : Fin 4 → Bool) : ℝ :=
  ∑ u : Bool, ∑ w : Bool, (1 / 2 : ℝ) * edge v u w *
    edge (3/4) u (pattern 0) * edge (3/4) w (pattern 3) *
    (if second then edge (3/4) u (pattern 2) * edge (3/4) w (pattern 1)
     else edge (3/4) u (pattern 1) * edge (3/4) w (pattern 2))

def firstPattern (i : Fin 4) : Bool := decide (i = 2 ∨ i = 3)

def secondPattern (i : Fin 4) : Bool := decide (i = 1 ∨ i = 3)

noncomputable def resampleRatio (j : Fin 3) : ℝ :=
  (4 : ℝ) ^ j.val * (1/2 : ℝ) ^ (2 - j.val)

noncomputable def binomialTwo (j : Fin 3) : ℝ :=
  if j.val = 1 then 1/2 else 1/4

noncomputable def firstMass (odds ratio : ℝ) : ℝ :=
  odds * ratio / (1 + odds * ratio)

noncomputable def bagFirst (odds : ℝ) : ℝ :=
  ∑ j, binomialTwo j * firstMass odds (resampleRatio j)

noncomputable def anchoredFirst (odds : ℝ) : ℝ :=
  ∑ j, binomialTwo j * firstMass odds (2 * resampleRatio j)

noncomputable def rellFirst : ℝ :=
  ∑ j, if 1 < resampleRatio j then binomialTwo j else 0

end AnchoredTrees
