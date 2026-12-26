module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace UniformCutset

noncomputable section

abbrev State := Fin 5
abbrev Channel (Source Target : Type) := Source → Target → ℝ
abbrev Vector := State → ℝ

def IsChannel {Source Target : Type} [Fintype Target] (K : Channel Source Target) : Prop :=
  (∀ i j, 0 ≤ K i j) ∧ ∀ i, ∑ j, K i j = 1

def compose {A B C : Type} [Fintype B] (K : Channel A B) (L : Channel B C) :
    Channel A C :=
  fun a c => ∑ b, K a b * L b c

def pi (_i : State) : ℝ := 1 / 5

def theta : ℝ := 1 / Real.sqrt 2

def reset {A : Type} [DecidableEq A] (h : ℝ) (nu : A → ℝ) : Channel A A :=
  fun i j => h * (if i = j then 1 else 0) + (1 - h) * nu j

def uniformBoundary (h : ℝ) : Channel State State := reset h pi

def edge : Channel State State := uniformBoundary theta

def eraseBoundary (h : ℝ) : Channel State (Option State)
  | _, none => 1 - h
  | i, some j => if i = j then h else 0

def erasureToUniform : Channel (Option State) State
  | none, j => pi j
  | some i, j => if i = j then 1 else 0

def diffuseNonuniform (h : ℝ) (nu : State → ℝ) : Channel State State :=
  fun i j => (1 / 5 : ℝ) * (if i = j then 1 else 0) +
    (1 - h / 5) * pi j - (1 - h) / 5 * nu j

def marginal {O : Type} [Fintype O] (K : Channel State O) (o : O) : ℝ :=
  (∑ i, K i o) / 5

def deviation {O : Type} [Fintype O] (K : Channel State O) (o : O) : Vector :=
  fun i => if marginal K o = 0 then 0 else K i o / marginal K o - 1

def meanInner (a b : Vector) : ℝ :=
  (∑ i, a i * b i) / 5

def squaredSize (a : Vector) : ℝ := meanInner a a

def variance {O : Type} [Fintype O] (K : Channel State O) : ℝ :=
  ∑ o, marginal K o * squaredSize (deviation K o)

def fourthMoment {O : Type} [Fintype O] (K : Channel State O) : ℝ :=
  ∑ o, marginal K o * (squaredSize (deviation K o)) ^ 2

def symmetric {O : Type} [Fintype O] (K : Channel State O) : Prop :=
  ∀ (e : Equiv.Perm State) (f : Vector → ℝ),
    (∑ o, marginal K o * f (fun i => deviation K o (e i))) =
    ∑ o, marginal K o * f (deviation K o)

def hideReplacement {O : Type} [Fintype O] (K : Channel State O) (r : ℝ) :
    Channel State O :=
  fun i o => r * K i o + (1 - r) * marginal K o

def transmit {O : Type} [Fintype O] (K : Channel State O) : Channel State O :=
  compose edge K

def joinChildren {O P : Type} [Fintype O] [Fintype P]
    (K : Channel State O) (L : Channel State P) : Channel State (O × P) :=
  fun i obs => transmit K i obs.1 * transmit L i obs.2

def tv {O : Type} [Fintype O] (K : Channel State O) (i j : State) : ℝ :=
  (∑ o, |K i o - K j o|) / 2

def GainProperty (R delta : ℝ) : Prop :=
  ∀ {O P : Type} [Fintype O] [Fintype P]
    (K : Channel State O) (L : Channel State P) (x : ℝ),
    IsChannel K → IsChannel L → symmetric K → symmetric L →
    0 < x → x ≤ delta → variance K = x → variance L = x →
    fourthMoment K ≤ R * x ^ 2 → fourthMoment L ≤ R * x ^ 2 →
    IsChannel (joinChildren K L) ∧ symmetric (joinChildren K L) ∧
      x + x ^ 2 / 32 ≤ variance (joinChildren K L) ∧
      fourthMoment (joinChildren K L) ≤ R * variance (joinChildren K L) ^ 2

/-- The finite tree up to a cutset. Each leaf of the view is a cutset vertex. -/
inductive View where
  | stop
  | one (child : View)
  | two (left right : View)

abbrev View.output (O : Type) : View → Type
  | .stop => O
  | .one child => child.output O
  | .two left right => left.output O × right.output O

abbrev View.outputFintype {O : Type} [Fintype O] : (cut : View) → Fintype (cut.output O)
  | .stop => inferInstanceAs (Fintype O)
  | .one child => child.outputFintype
  | .two left right =>
    letI := left.outputFintype (O := O)
    letI := right.outputFintype (O := O)
    inferInstanceAs (Fintype (left.output O × right.output O))

instance {O : Type} [Fintype O] (cut : View) : Fintype (cut.output O) :=
  cut.outputFintype

def phase (L depth : Nat) : Nat := depth % (L + 1)

inductive IsCutset (L : Nat) : Nat → View → Prop where
  | stop (depth : Nat) : IsCutset L depth .stop
  | one {depth child} (atUnary : phase L depth = L)
      (below : IsCutset L (depth + 1) child) : IsCutset L depth (.one child)
  | two {depth left right} (atBinary : phase L depth < L)
      (leftBelow : IsCutset L (depth + 1) left)
      (rightBelow : IsCutset L (depth + 1) right) : IsCutset L depth (.two left right)

abbrev Address := List Bool

def legalAddress (L : Nat) : Nat → Address → Prop
  | _, [] => True
  | depth, edgeChoice :: rest =>
    (phase L depth < L ∨ edgeChoice = false) ∧ legalAddress L (depth + 1) rest

def endPrefix (ray : Nat → Bool) (n : Nat) : Address :=
  List.ofFn fun k : Fin n => ray k.val

def legalEnd (L depth : Nat) (ray : Nat → Bool) : Prop :=
  ∀ n, legalAddress L depth (endPrefix ray n)

def IsAntichain (cut : Finset Address) : Prop :=
  ∀ x ∈ cut, ∀ y ∈ cut, (∃ suffix, y = x ++ suffix) → x = y

def MeetsAllEnds (L depth : Nat) (cut : Finset Address) : Prop :=
  ∀ ray : Nat → Bool, legalEnd L depth ray →
    ∃ x ∈ cut, x = endPrefix ray x.length

def View.addresses : View → List Address
  | .stop => [[]]
  | .one child => child.addresses.map (fun a => false :: a)
  | .two left right =>
    left.addresses.map (fun a => false :: a) ++ right.addresses.map (fun a => true :: a)

def View.observe {O : Type} [Fintype O] (boundary : Channel State O) :
    (cut : View) → Channel State (cut.output O)
  | .stop => boundary
  | .one child => transmit (child.observe boundary)
  | .two left right => joinChildren (left.observe boundary) (right.observe boundary)

def View.cutsetWeight (g : ℝ) : Nat → View → ℝ
  | depth, .stop => (g ^ depth)⁻¹
  | depth, .one child => child.cutsetWeight g (depth + 1)
  | depth, .two left right =>
    left.cutsetWeight g (depth + 1) + right.cutsetWeight g (depth + 1)

def branchingValue (L : Nat) : ℝ :=
  (2 : ℝ) ^ ((L : ℝ) / ((L : ℝ) + 1))

def vanishingCutsetSum (L : Nat) (g : ℝ) : Prop :=
  ∀ eps : ℝ, 0 < eps → ∃ cut, IsCutset L 0 cut ∧ cut.cutsetWeight g 0 < eps

def target (L : Nat) (a : ℝ) (depth : Nat) : ℝ :=
  a * (1 - (phase L depth : ℝ) / (2 * (L : ℝ)))

def separates {O : Type} [Fintype O] (L : Nat) (c : ℝ) (boundary : Channel State O) :
    Prop :=
  ∀ cut, IsCutset L 0 cut → ∀ i j, i ≠ j → c ≤ tv (cut.observe boundary) i j

end

end UniformCutset
