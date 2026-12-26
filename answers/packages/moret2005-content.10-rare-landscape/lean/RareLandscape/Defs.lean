module

public import Mathlib

@[expose] public section

namespace RareLandscape

noncomputable section
open Filter
open scoped BigOperators Topology

variable {S X V : Type*}
variable [Fintype S] [Fintype X] [Fintype V]
variable [DecidableEq S] [DecidableEq X] [DecidableEq V]

abbrev Times (V : Type*) := V × V → ℝ
abbrev Pattern (X S : Type*) := X → S

/-- A binary tree with an explicit orientation away from its internal root. -/
structure Tree (X V : Type*) [DecidableEq V] where
  shape : SimpleGraph V
  isTree : shape.IsTree
  leaf : X ↪ V
  leaf_degree : ∀ x, (shape.neighborSet (leaf x)).ncard = 1
  other_degree : ∀ v ∉ Set.range leaf, (shape.neighborSet v).ncard = 3
  root : V
  internal_root : root ∉ Set.range leaf
  arcs : Finset (V × V)
  orientation : ∀ u v, (u,v) ∈ arcs ↔
    shape.Adj u v ∧
    ∃ p : shape.Walk root v, p.IsPath ∧ u ∈ p.support

def IsBelow (T : Tree X V) (v : V) (x : X) : Prop :=
  ∃ p : T.shape.Walk T.root (T.leaf x), p.IsPath ∧ v ∈ p.support

def EdgePattern (T : Tree X V) (e : V × V) (g h : S) : Pattern X S := by
  classical
  exact fun x => if IsBelow T e.2 x then h else g

def Rate (Q : Matrix S S ℝ) : Prop :=
  (∀ g h, g ≠ h → 0 ≤ Q g h) ∧ ∀ g, (∑ h, Q g h) = 0

def Stationary (π : S → ℝ) (Q : Matrix S S ℝ) : Prop :=
  ∀ h, (∑ g, π g * Q g h) = 0

def Reversible (π : S → ℝ) (Q : Matrix S S ℝ) : Prop :=
  ∀ g h, π g * Q g h = π h * Q h g

inductive JumpWalk (Q : Matrix S S ℝ) : S → S → ℕ → Prop
  | nil (g) : JumpWalk Q g g 0
  | cons {g h j k} : g ≠ h → 0 < Q g h → JumpWalk Q h j k → JumpWalk Q g j (k+1)

def JumpDistance (Q : Matrix S S ℝ) (g h : S) : ℕ :=
  sInf {k | JumpWalk Q g h k}

def ExitRate (π : S → ℝ) (Q : Matrix S S ℝ) : ℝ := -(∑ g, π g * Q g g)

structure Truth (S X V : Type*) [Fintype S] [DecidableEq V] where
  topology : Tree X V
  pi : S → ℝ
  positive : ∀ g, 0 < pi g
  total : (∑ g, pi g) = 1
  generator : V × V → Matrix S S ℝ
  scale : Times V
  scales_pos : ∀ e ∈ topology.arcs, 0 < scale e
  rate : ∀ e ∈ topology.arcs, Rate (generator e)
  stationary : ∀ e ∈ topology.arcs, Stationary pi (generator e)
  exits_pos : ∀ e ∈ topology.arcs, 0 < ExitRate pi (generator e)

structure Fit (S : Type*) [Fintype S] (pi : S → ℝ) where
  Q : Matrix S S ℝ
  rate : Rate Q
  reversible : Reversible pi Q
  connected : ∀ g h, ∃ k, JumpWalk Q g h k

def Transition (Q : Matrix S S ℝ) (time : ℝ) (g h : S) : ℝ :=
  (NormedSpace.exp (𝔸 := Matrix S S ℝ) (time • Q)) g h

def LeafMatch (T : Tree X V) (y : Pattern X S) (η : V → S) : Prop :=
  ∀ x, η (T.leaf x) = y x

open Classical in
def Law (T : Tree X V) (π : S → ℝ) (Q : V × V → Matrix S S ℝ)
    (time : Times V) (y : Pattern X S) : ℝ :=
  ∑ η ∈ Finset.univ.filter (LeafMatch T y),
    π (η T.root) * ∏ e ∈ T.arcs, Transition (Q e) (time e) (η e.1) (η e.2)

def TrueLaw (P : Truth S X V) (ε : ℝ) : Pattern X S → ℝ :=
  Law P.topology P.pi P.generator (fun e => ε * P.scale e)

def FittedLaw (P : Truth S X V) (F : Fit S P.pi) (T : Tree X V) (t : Times V) :
    Pattern X S → ℝ := Law T P.pi (fun _ => F.Q) t

def IsDistance (d : S → S → ℝ) : Prop :=
  (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
  (∀ x y, d x y = d y x) ∧ (∀ x y z, d x z ≤ d x y + d y z)

def Parsimony (T : Tree X V) (d : S → S → ℝ) (y : Pattern X S) : ℝ :=
  sInf {r | ∃ η : V → S, LeafMatch T y η ∧ r = ∑ e ∈ T.arcs, d (η e.1) (η e.2)}

def CutCost (T : Tree X V) (side : X → Bool) : ℕ :=
  sInf {v | ∃ η : V → Bool, LeafMatch T side η ∧
    v = ∑ e ∈ T.arcs, if η e.1 = η e.2 then 0 else 1}

def MeanParsimony (P : Truth S X V) (T : Tree X V) (d : S → S → ℝ) (ε : ℝ) : ℝ :=
  ∑ y : Pattern X S, TrueLaw P ε y * Parsimony T d y

open Classical in
def EdgeCut (P : Truth S X V) (T : Tree X V) (e : V × V) : ℕ :=
  CutCost T (fun x => decide (IsBelow P.topology e.2 x))

def ParsimonySlope (P : Truth S X V) (T : Tree X V) (d : S → S → ℝ) : ℝ :=
  ∑ e ∈ P.topology.arcs, (P.scale e * (∑ g, ∑ h, P.pi g * P.generator e g h * d g h)) *
    ((EdgeCut P T e : ℝ) - 1)

open Classical in
def Weight (P : Truth S X V) (y : Pattern X S) : ℝ :=
  ∑ e ∈ P.topology.arcs, ∑ g, ∑ h,
    if g ≠ h ∧ EdgePattern P.topology e g h = y
      then P.scale e * P.pi g * P.generator e g h else 0

open Classical in
def SinglePatterns (P : Truth S X V) : Finset (Pattern X S) :=
  Finset.univ.filter fun y => 0 < Weight P y

def HistCount (T : Tree X V) (Q : Matrix S S ℝ) (η : V → S) : ℕ :=
  ∑ e ∈ T.arcs, JumpDistance Q (η e.1) (η e.2)

def MinCount (T : Tree X V) (Q : Matrix S S ℝ) (y : Pattern X S) : ℕ :=
  sInf {k | ∃ η : V → S, LeafMatch T y η ∧ k = HistCount T Q η}

def JumpCoefficient (Q : Matrix S S ℝ) (g h : S) : ℝ :=
  let d := JumpDistance Q g h
  (Q ^ d) g h / (d.factorial : ℝ)

open Classical in
def LeadingPoly (T : Tree X V) (π : S → ℝ) (Q : Matrix S S ℝ)
    (z : Times V) (y : Pattern X S) : ℝ :=
  ∑ η ∈ Finset.univ.filter
       (fun η => LeafMatch T y η ∧ HistCount T Q η = MinCount T Q y),
    π (η T.root) * ∏ e ∈ T.arcs,
      JumpCoefficient Q (η e.1) (η e.2) * (z e) ^ JumpDistance Q (η e.1) (η e.2)

def Length (T : Tree X V) (t : Times V) : ℝ := ∑ e ∈ T.arcs, t e
def NonnegTimes (T : Tree X V) (t : Times V) : Prop := ∀ e ∈ T.arcs, 0 ≤ t e

def C0 (P : Truth S X V) : ℝ := ∑ g, P.pi g * Real.log (P.pi g)
def C1 (P : Truth S X V) : ℝ :=
  ∑ g, (P.pi g * ∑ e ∈ P.topology.arcs, P.scale e * P.generator e g g) * Real.log (P.pi g)

def K (P : Truth S X V) (F : Fit S P.pi) (T : Tree X V) : ℝ :=
  ∑ y ∈ SinglePatterns P, Weight P y * (MinCount T F.Q y : ℝ)

def FitScore (P : Truth S X V) (F : Fit S P.pi) (T : Tree X V)
    (ε : ℝ) (t : Times V) : ℝ :=
  ∑ y : Pattern X S, TrueLaw P ε y * Real.log (FittedLaw P F T t y)

def ValidTime (P : Truth S X V) (F : Fit S P.pi) (T : Tree X V)
    (ε : ℝ) (t : Times V) : Prop :=
  NonnegTimes T t ∧ ∀ y, 0 < TrueLaw P ε y → 0 < FittedLaw P F T t y

def Profile (P : Truth S X V) (F : Fit S P.pi) (T : Tree X V) (ε : ℝ) : ℝ :=
  sSup {r | ∃ t, ValidTime P F T ε t ∧ r = FitScore P F T ε t}

def CoeffScore (P : Truth S X V) (F : Fit S P.pi) (T : Tree X V) (z : Times V) : ℝ :=
  (∑ y ∈ SinglePatterns P, Weight P y * Real.log (LeadingPoly T P.pi F.Q z y)) -
    ExitRate P.pi F.Q * Length T z

def CoeffMax (P : Truth S X V) (F : Fit S P.pi) (T : Tree X V) : ℝ :=
  sSup {r | ∃ z, NonnegTimes T z ∧
    (∀ y ∈ SinglePatterns P, 0 < LeadingPoly T P.pi F.Q z y) ∧ r = CoeffScore P F T z}

def RightZero : Filter ℝ := nhdsWithin 0 (Set.Ioi 0)

def NearOptimal (P : Truth S X V) (F : Fit S P.pi) (T : Tree X V)
    (t : ℝ → Times V) : Prop :=
  (∀ ε > 0, ValidTime P F T ε (t ε)) ∧
  Tendsto (fun ε => (Profile P F T ε - FitScore P F T ε (t ε)) / ε)
    RightZero (𝓝 0)

def Undirected (a b u v : V) : Prop := (u = a ∧ v = b) ∨ (u = b ∧ v = a)

def AfterSwap (src out : Tree X V) (a b x y : V) : Prop :=
  src.leaf = out.leaf ∧ ∀ u v,
    out.shape.Adj u v ↔
      (src.shape.Adj u v ∧ ¬ Undirected a x u v ∧ ¬ Undirected b y u v) ∨
      Undirected a y u v ∨ Undirected b x u v

def NNIChoices (src T1 T2 : Tree X V) (a b : V) : Prop :=
  ∃ x₀ x₁ y₀ y₁ : V, [a,b,x₀,x₁,y₀,y₁].Nodup ∧
    src.shape.Adj a b ∧ src.shape.Adj a x₀ ∧ src.shape.Adj a x₁ ∧
    src.shape.Adj b y₀ ∧ src.shape.Adj b y₁ ∧
    AfterSwap src T1 a b x₁ y₀ ∧ AfterSwap src T2 a b x₁ y₁

end
end RareLandscape
