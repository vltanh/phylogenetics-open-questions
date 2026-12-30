module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

open scoped BigOperators

noncomputable section

namespace IndependentSwitching

universe u v w z

structure FiniteLaw (A : Type u) [Fintype A] where
  mass : A → ℝ
  nonneg : ∀ a, 0 ≤ mass a
  total : ∑ a, mass a = 1

def mean {A : Type u} [Fintype A] (P : FiniteLaw A) (f : A → ℝ) : ℝ :=
  ∑ a, P.mass a * f a

def emissionWeight {T : Type u} {I : Type v} {A : Type w}
    [Fintype I] [Fintype A] (P : T → FiniteLaw A)
    (state : I → T) (x : I → A) : ℝ :=
  ∏ i, (P (state i)).mass (x i)

def productScore {I : Type u} {A : Type v} [Fintype I]
    (g : I → A → ℝ) (x : I → A) : ℝ :=
  ∏ i, g i (x i)

def conditionalScore {T : Type u} {I : Type v} {A : Type w}
    [Fintype I] [Fintype A] (P : T → FiniteLaw A)
    (g : I → A → ℝ) (state : I → T) : ℝ :=
  ∏ i, mean (P (state i)) (g i)

def blockMass {O : Type u} {T : Type v} {I : Type w} {A : Type z}
    [Fintype O] [Fintype I] [Fintype A]
    (W : FiniteLaw O) (P : T → FiniteLaw A) (state : O → I → T)
    (x : I → A) : ℝ :=
  ∑ o, W.mass o * emissionWeight P (state o) x

def observedScore {O : Type u} {T : Type v} {I : Type w} {A : Type z}
    [Fintype O] [Fintype I] [DecidableEq I] [Fintype A]
    (W : FiniteLaw O) (P : T → FiniteLaw A) (state : O → I → T)
    (g : I → A → ℝ) : ℝ :=
  ∑ x : I → A, blockMass W P state x * productScore g x

def initialMass {O : Type u} {T : Type v} [Fintype O] [DecidableEq T]
    (W : FiniteLaw O) (initial : O → T) (t : T) : ℝ :=
  ∑ o, if initial o = t then W.mass o else 0

def changeMass {O : Type u} {T : Type v} {I : Type w}
    [Fintype O] [Fintype I] [DecidableEq T]
    (W : FiniteLaw O) (initial : O → T) (state : O → I → T) : ℝ :=
  ∑ o, if (∀ i, state o i = initial o) then 0 else W.mass o

def indicator {T : Type u} [DecidableEq T] (s t : T) : ℝ :=
  if s = t then 1 else 0

def centeredFactor {T : Type u} {I : Type v} {A : Type w} [Fintype A]
    (P : T → FiniteLaw A) (t : T) (rival : I → T)
    (probe : I → A → ℝ) (i : I) (a : A) : ℝ :=
  (probe i a - mean (P (rival i)) (probe i)) /
    (mean (P t) (probe i) - mean (P (rival i)) (probe i))

def scoreBound {T : Type u} {I : Type v} {A : Type w}
    [Fintype I] [Fintype A]
    (P : T → FiniteLaw A) (t : T) (rival : I → T)
    (probe : I → A → ℝ) : ℝ :=
  ∏ i, 1 / |mean (P t) (probe i) - mean (P (rival i)) (probe i)|

def bernoulliMass (p : ℝ) (b : Bool) : ℝ :=
  if b then p else 1 - p

def switchMass {J : Type u} [Fintype J] (p : J → ℝ) (mask : J → Bool) : ℝ :=
  ∏ j, bernoulliMass (p j) (mask j)

def noSwitchMass {J : Type u} [Fintype J] (p : J → ℝ) : ℝ :=
  ∏ j, (1 - p j)

def switchBudget {J : Type u} [Fintype J] (p : J → ℝ) : ℝ :=
  ∑ j, p j

/- A switch indexed by j occurs between sites j and j+1. Site i therefore uses
   exactly the switches j<i. Parity is cumulative XOR, written arithmetically to
   avoid an order-dependent fold. -/
def xorState {r L : ℕ}
    (o : (Fin r → Bool) × ((Fin (L - 1) × Fin r) → Bool))
    (i : Fin L) (v : Fin r) : Bool :=
  Bool.xor (o.1 v) (decide
    ((∑ j : Fin (L - 1),
      if j.val < i.val then (if o.2 (j, v) then (1 : ℕ) else 0) else 0) % 2 = 1))

def vertexSwitchProbability {r L : ℕ} (p : Fin r → ℝ)
    (jv : Fin (L - 1) × Fin r) : ℝ := p jv.2

end IndependentSwitching

end

open scoped BigOperators
noncomputable section

namespace IndependentSwitching

universe u v

def bitTransition (p : ℝ) (a b : Bool) : ℝ := if a = b then 1 - p else p

def cubeTransition {I : Type u} [Fintype I] (p : I → ℝ)
    (x y : I → Bool) : ℝ := ∏ i, bitTransition (p i) (x i) (y i)

def matrixSquare {S : Type u} [Fintype S] (K : S → S → ℝ) (x y : S) : ℝ :=
  ∑ z, K x z * K z y

def squaredRate (p : ℝ) : ℝ := 2 * p * (1 - p)

def cubeBetween {I : Type u} (x y z : I → Bool) : Prop :=
  ∀ i, x i = y i → z i = x i

def cubeFlip {I : Type u} [DecidableEq I] (x : I → Bool) (i : I) : I → Bool :=
  fun j => if j = i then !(x j) else x j

def matrixEdge {S : Type u} (K : S → S → ℝ) (x y : S) : Prop :=
  x ≠ y ∧ ∀ z, K x z * K z y = K x x * K x y → z = x ∨ z = y

def edgeRate {S : Type u} (K : S → S → ℝ) (x y : S) : ℝ :=
  K x y / (K x x + K x y)

def boundaryFrozenRates : Bool → ℝ := fun b => if b then 0 else 1
def boundaryFlippingRates : Bool → ℝ := fun _ => 1

def shearBits (x : Bool → Bool) : Bool → Bool :=
  fun b => if b then Bool.xor (x false) (x true) else x false

end IndependentSwitching

end

open scoped BigOperators
noncomputable section

namespace IndependentSwitching

universe u v w

def halfKernel {I : Type u} {J : Type v} [Fintype I] [Fintype J]
    (p : I → ℝ) (x y : (I → Bool) × (J → Bool)) : ℝ :=
  cubeTransition (Sum.elim p (fun _ : J => (1 / 2 : ℝ)))
    (Sum.elim x.1 x.2) (Sum.elim y.1 y.2)

def sameTransitionRow {S : Type u} (K : S → S → ℝ) (x y : S) : Prop :=
  ∀ z, K x z = K y z

end IndependentSwitching

end

namespace IndependentSwitching

section

open Finset

universe u

/-- A reduction at leaves a,b. The boolean marks b as the reticulation leaf. -/
structure Peel (X : Type u) where
  a : X
  b : X
  hybrid : Bool

inductive PairKind where
  | ordinary | hybrid | other
  deriving DecidableEq

variable {X : Type u} [DecidableEq X]

/-- The kind of a leaf pair, tracked directly through the cherry insertions. -/
def pairKind : List (Peel X) → X → X → PairKind
  | [], _, _ => .other
  | t :: w, x, y =>
      if (x = t.a ∧ y = t.b) ∨ (x = t.b ∧ y = t.a) then
        if t.hybrid then .hybrid else .ordinary
      else if x = t.b ∨ y = t.b then
        if t.hybrid ∧ pairKind w x y = .ordinary then .hybrid else .other
      else if x = t.a ∨ y = t.a then .other
      else pairKind w x y

/-- The generating function of resolved lengths, evaluated at z.
Only distinct, active leaf pairs enter the observations. -/
noncomputable def pairSignal (z : ℝ) : List (Peel X) → X → X → ℝ
  | [], _, _ => z ^ 4
  | t :: w, x, y =>
      if (x = t.a ∧ y = t.b) ∨ (x = t.b ∧ y = t.a) then
        if t.hybrid then (z ^ 3 + z ^ 2 * pairSignal z w x y) / 2 else z ^ 2
      else if x = t.b then
        if t.hybrid then (z ^ 2 * pairSignal z w t.a y + z * pairSignal z w x y) / 2
        else z * pairSignal z w t.a y
      else if y = t.b then
        if t.hybrid then (z ^ 2 * pairSignal z w x t.a + z * pairSignal z w x y) / 2
        else z * pairSignal z w x t.a
      else if x = t.a ∨ y = t.a then z * pairSignal z w x y
      else pairSignal z w x y

def peelablePairs (S : Set X) (w : List (Peel X)) : Set (X × X) :=
  {xy | xy.1 ∈ S ∧ xy.2 ∈ S ∧ xy.1 ≠ xy.2 ∧ pairKind w xy.1 xy.2 ≠ .other}

/-- A fixed choice of a reducible pair determines the reduction order.
A hybrid step can reverse the chosen pair in order to put the hybrid last. -/
def orderedHistory (pick : Set (X × X) → X × X) : Set X → List (Peel X) → Prop
  | _, [] => True
  | S, t :: w =>
      t.a ∈ S ∧ t.b ∈ S ∧ t.a ≠ t.b ∧
      (t.hybrid = true → ∃ c ∈ S, c ≠ t.a ∧ c ≠ t.b) ∧
      (pick (peelablePairs S (t :: w)) = (t.a, t.b) ∨
        (t.hybrid = true ∧ pick (peelablePairs S (t :: w)) = (t.b, t.a))) ∧
      orderedHistory pick (if t.hybrid then S else S \ {t.b}) w

def sameSignals (S : Set X) (z : ℝ) (w v : List (Peel X)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → pairSignal z w x y = pairSignal z v x y

end

end IndependentSwitching

namespace IndependentSwitching

section

open Finset

universe u v

variable {X : Type u} [DecidableEq X] {A : Type v} [Fintype A] [DecidableEq A]

/-- Leaf distances in one resolution of a cherry insertion.
The flag selects the parent away from a at a hybrid insertion. -/
def insertDistances (t : Peel X) (far : Bool) (d : X → X → ℕ) (x y : X) : ℕ :=
  if (x = t.a ∧ y = t.b) ∨ (x = t.b ∧ y = t.a) then
    if t.hybrid then (if far then d x y + 2 else 3) else 2
  else if x = t.b then
    if t.hybrid then (if far then d x y + 1 else d t.a y + 2) else d t.a y + 1
  else if y = t.b then
    if t.hybrid then (if far then d x y + 1 else d x t.a + 2) else d x t.a + 1
  else if x = t.a ∨ y = t.a then d x y + 1
  else d x y

/-- Uniform initial parent choices. Terminal histories have no active pair. -/
noncomputable def resolutionMean : List (Peel X) → ((X → X → ℕ) → ℝ) → ℝ
  | [], f => f (fun _ _ => 4)
  | t :: w, f =>
    let g := f ∘ insertDistances t false
    if t.hybrid then (resolutionMean w g + resolutionMean w (f ∘ insertDistances t true)) / 2
    else resolutionMean w g

/-- Mutations on a path with one transition probability per alternative letter. -/
noncomputable def pathChannel (μ : ℝ) (a b : A) : ℕ → ℝ
  | 0 => indicator a b
  | d + 1 =>
    ∑ c, pathChannel μ a c d *
      (if c = b then 1 - ((Fintype.card A : ℝ) - 1) * μ else μ)

noncomputable def pairLaw (μ : ℝ) (w : List (Peel X)) (x y : X) (a b : A) : ℝ :=
  resolutionMean w (fun d => pathChannel μ a b (d x y) / Fintype.card A)

end

end IndependentSwitching

namespace IndependentSwitching

section

open Finset

universe u v

variable {I : Type u} [Fintype I] [DecidableEq I] {A : Type v} [Fintype A]

noncomputable def twoSiteMass (p : I → ℝ) (P : (I → Bool) → FiniteLaw A) (a b : A) : ℝ :=
  (∑ x, ∑ y, cubeTransition p x y * (P x).mass a * (P y).mass b) / 2 ^ Fintype.card I

noncomputable def cubeScore (p : I → ℝ) (g : (I → Bool) → ℝ) : ℝ :=
  ∑ x, ∑ y, cubeTransition p x y * g x * g y

end

end IndependentSwitching

open scoped BigOperators Classical
open Finset IndependentSwitching
noncomputable section
namespace IndependentSwitchingChallenge
universe u v w z

set_option linter.unusedSectionVars false
set_option warningAsError false

section

variable {X : Type u} [DecidableEq X] {A : Type v} [Fintype A] [DecidableEq A]

theorem resolution_affine (w : List (Peel X)) (f : (X → X → ℕ) → ℝ) (a b : ℝ) :
    resolutionMean w (fun d => a * f d + b) = a * resolutionMean w f + b := by
  sorry

theorem resolution_signal (w : List (Peel X)) (z : ℝ) (x y : X) :
    resolutionMean w (fun d => z ^ d x y) = pairSignal z w x y := by
  sorry

theorem path_channel_total (μ : ℝ) (a : A) (n : ℕ) :
    (∑ b, pathChannel μ a b n) = 1 := by
  sorry

theorem path_channel_contrast (μ : ℝ) (a b : A) (n : ℕ) :
    Fintype.card A * pathChannel μ a b n - 1 =
      (1 - Fintype.card A * μ) ^ n * (Fintype.card A * indicator a b - 1) := by
  sorry

theorem pair_law_contrast (μ : ℝ) (w : List (Peel X)) (x y : X) (a : A) :
    (Fintype.card A : ℝ) ^ 2 * pairLaw μ w x y a a - 1 =
      ((Fintype.card A : ℝ) - 1) * pairSignal (1 - Fintype.card A * μ) w x y := by
  sorry

end

section

variable {X : Type u} [DecidableEq X]

theorem pair_kind_test (w : List (Peel X)) (x y : X) :
    (pairKind w x y = .ordinary ↔ pairSignal (1 / 2) w x y = 1 / 4) ∧
    (pairKind w x y = .hybrid ↔
      1 / 16 < pairSignal (1 / 2) w x y ∧ pairSignal (1 / 2) w x y < 1 / 8) := by
  sorry

theorem pair_signal_pos (w : List (Peel X)) (x y : X) (z : ℝ) (hz : 0 < z) :
    0 < pairSignal z w x y := by
  sorry

theorem hybrid_orientation (t : Peel X) (w : List (Peel X)) (c : X)
    (hab : t.a ≠ t.b) (ha : c ≠ t.a) (hb : c ≠ t.b) (ht : t.hybrid = true) :
    pairSignal 2 (t :: w) t.a c < pairSignal 2 (t :: w) t.b c := by
  sorry

theorem ordered_history_unique (pick : Set (X × X) → X × X) (S : Set X)
    (w v : List (Peel X)) (hw : orderedHistory pick S w) (hv : orderedHistory pick S v)
    (hh : sameSignals S (1 / 2) w v) (hd : sameSignals S 2 w v) : w = v := by
  sorry

theorem pair_polynomial (w : List (Peel X)) (x y : X) :
    ∃ f : Polynomial ℝ, ∀ z : ℝ, pairSignal z w x y = f.eval z := by
  sorry

theorem generic_history_recovery [Finite X] (pick : Set (X × X) → X × X)
    (S : Set X) (n : ℕ) :
    ∃ E : Set ℝ, E.Finite ∧ ∀ z ∉ E, ∀ w v : List (Peel X),
      w.length ≤ n → v.length ≤ n → orderedHistory pick S w → orderedHistory pick S v →
      sameSignals S z w v → w = v := by
  sorry

end

section

variable {X : Type u} [DecidableEq X] {A : Type v} [Fintype A] [DecidableEq A]

theorem single_site_history_recovery [Finite X] (pick : Set (X × X) → X × X)
    (S : Set X) (n : ℕ) (a : A) (hk : 1 < Fintype.card A) :
    ∃ E : Set ℝ, E.Finite ∧ ∀ μ : ℝ, 1 - Fintype.card A * μ ∉ E →
      ∀ w v : List (Peel X), w.length ≤ n → v.length ≤ n →
      orderedHistory pick S w → orderedHistory pick S v →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → pairLaw μ w x y a a = pairLaw μ v x y a a) → w = v := by
  sorry

end

section

variable {X : Type u} [DecidableEq X]

theorem radial_extension (w v : List (Peel X)) (x y : X) (R : ℕ) (z : ℝ)
    (hw : (w.filter Peel.hybrid).length ≤ R) (hv : (v.filter Peel.hybrid).length ≤ R)
    (hz : 0 < z) (hs : (2 : ℝ)^R * z < 1)
    (h : pairSignal z w x y = pairSignal z v x y) (t : ℝ) :
    pairSignal t w x y = pairSignal t v x y := by
  sorry

theorem explicit_history_recovery (pick : Set (X × X) → X × X) (S : Set X)
    (w v : List (Peel X)) (R : ℕ) (z : ℝ)
    (hw : (w.filter Peel.hybrid).length ≤ R) (hv : (v.filter Peel.hybrid).length ≤ R)
    (ow : orderedHistory pick S w) (ov : orderedHistory pick S v)
    (hz : 0 < z) (hs : (2 : ℝ)^R * z < 1) (h : sameSignals S z w v) :
    w = v := by
  sorry

theorem rational_extension (w v : List (Peel X)) (x y : X) (R a b : ℕ)
    (hw : (w.filter Peel.hybrid).length ≤ R) (hv : (v.filter Peel.hybrid).length ≤ R)
    (ha : 0 < a) (hab : a < b) (hc : a.Coprime b) (hb : 2^R < a+b)
    (h : pairSignal (a / (b : ℝ)) w x y = pairSignal (a / (b : ℝ)) v x y) (t : ℝ) :
    pairSignal t w x y = pairSignal t v x y := by
  sorry

theorem rational_history_recovery (pick : Set (X × X) → X × X) (S : Set X)
    (w v : List (Peel X)) (R a b : ℕ)
    (hw : (w.filter Peel.hybrid).length ≤ R) (hv : (v.filter Peel.hybrid).length ≤ R)
    (ow : orderedHistory pick S w) (ov : orderedHistory pick S v)
    (ha : 0 < a) (hab : a < b) (hc : a.Coprime b) (hb : 2^R < a+b)
    (h : sameSignals S (a / (b : ℝ)) w v) : w = v := by
  sorry

theorem rational_mass_collision (N a b : ℕ) (ha : 0 < a) (hab : a < b) (h : a+b ≤ N) :
    let f := fun z : ℝ => (a : ℝ) * z^2 + (N-a-b : ℕ) * z^3 + (b : ℝ) * z^4
    let g := fun z : ℝ => (N : ℝ) * z^3
    a + (N-a-b) + b = N ∧ f (a / (b : ℝ)) = g (a / (b : ℝ)) ∧ f 2 ≠ g 2 := by
  sorry

theorem unknown_fidelity (pick : Set (X × X) → X × X) (S : Set X)
    (w v : List (Peel X)) (z q : ℝ)
    (ow : orderedHistory pick S w) (ov : orderedHistory pick S v)
    (hw : w ≠ []) (hv : v ≠ []) (hz : 0 < z) (hz' : z < 1) (hq : 0 < q) (hq' : q < 1)
    (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ f : ℝ → ℝ,
      resolutionMean w (fun d => f (z ^ d x y)) =
      resolutionMean v (fun d => f (q ^ d x y))) :
    z = q ∧ w = v := by
  sorry

end

section

variable {I : Type u} [Fintype I] [DecidableEq I] {A : Type v} [Fintype A]

theorem two_site_moment (p : I → ℝ) (P : (I → Bool) → FiniteLaw A) (f : A → ℝ) :
    (∑ a, ∑ b, twoSiteMass p P a b * f a * f b) =
      cubeScore p (fun x => mean (P x) f) / 2 ^ Fintype.card I := by
  sorry

theorem score_ignores_flip (p q : I → ℝ) (g : (I → Bool) → ℝ) (i : I)
    (hr : ∀ j, j ≠ i → p j = q j) (hg : ∀ y, g (cubeFlip y i) = g y) :
    cubeScore p g = cubeScore q g := by
  sorry

theorem residual_factor (p : I → ℝ) (g : (I → Bool) → ℝ) (i : I)
    (hg : ∀ x, x i = false → g x = 0) :
    cubeScore p g = (1 - p i) * cubeScore (Function.update p i 0) g := by
  sorry

theorem residual_positive (p : I → ℝ) (g : (I → Bool) → ℝ) (i : I)
    (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (hi : p i = 0)
    (hz : ∀ x, x i = false → g x = 0) (hg : ∀ x, x i = true → 0 < g x) :
    0 < cubeScore p g := by
  sorry

end

section

variable {I : Type u} [Fintype I] [DecidableEq I] {A : Type v} [Fintype A]
variable {J : Type u} [LinearOrder J] [Fintype J]

theorem named_rates (p q : J → ℝ) (P : (J → Bool) → FiniteLaw A) (f : J → A → ℝ)
    (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (hz : ∀ i x, x i = false → mean (P x) (f i) = 0)
    (hpos : ∀ i x, x i = true → 0 < mean (P x) (f i))
    (hprior : ∀ i j, i < j → ∀ x, mean (P (cubeFlip x j)) (f i) = mean (P x) (f i))
    (h : ∀ a b, twoSiteMass p P a b = twoSiteMass q P a b) :
    p = q := by
  sorry

end

section

variable {X : Type u} [Fintype X] [DecidableEq X] {A : Type v} [Fintype A] [DecidableEq A]
  {I : Type w} [Fintype I] [LinearOrder I]

theorem landmark_rates (p q : I → ℝ) (P : (I → Bool) → FiniteLaw (X → A))
    (x y : I → X) (a : A) (μ : ℝ) (hk : 1 < Fintype.card A)
    (hz : 0 < 1 - Fintype.card A * μ) (hμ : 0 < μ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (d : I → (I → Bool) → ℕ) (l : I → ℕ)
    (hpath : ∀ i b, mean (P b) (fun s => indicator (s (x i)) a * indicator (s (y i)) a) =
      pathChannel μ a a (d i b) / Fintype.card A)
    (short : ∀ i b, b i = false → d i b = l i)
    (long : ∀ i b, b i = true → l i < d i b)
    (prior : ∀ i j, i < j → ∀ b, d i (cubeFlip b j) = d i b)
    (h : ∀ s t, twoSiteMass p P s t = twoSiteMass q P s t) :
    p = q := by
  sorry

end

section

variable {T : Type u} {I : Type v} {A : Type w}
  [Fintype I] [DecidableEq I] [Fintype A]

theorem product_moment (P : T → FiniteLaw A) (g : I → A → ℝ) (state : I → T) :
    (∑ x : I → A, emissionWeight P state x * productScore g x) =
      conditionalScore P g state := by
  sorry

theorem emission_normalized (P : T → FiniteLaw A) (state : I → T) :
    (∑ x : I → A, emissionWeight P state x) = 1 := by
  sorry

end

section

variable {O : Type u} {T : Type v} {I : Type w} {A : Type z}
  [Fintype O] [DecidableEq T] [Fintype I] [DecidableEq I] [Fintype A]

theorem block_mass_normalized (W : FiniteLaw O) (P : T → FiniteLaw A)
    (state : O → I → T) : (∑ x : I → A, blockMass W P state x) = 1 := by
  sorry

end

section

variable {T : Type u} {I : Type v} {A : Type w}
  [DecidableEq T] [Fintype I] [DecidableEq I] [Fintype A]

theorem dual_score (P : T → FiniteLaw A) (t : T)
    (rival : I → T) (probe : I → A → ℝ)
    (hsep : ∀ i, mean (P t) (probe i) ≠ mean (P (rival i)) (probe i))
    (hcover : ∀ s, s ≠ t → ∃ i, rival i = s) (s : T) :
    conditionalScore P (centeredFactor P t rival probe) (fun _ => s) =
      indicator s t := by
  sorry

theorem centered_factor_bound (P : T → FiniteLaw A) (t : T)
    (rival : I → T) (probe : I → A → ℝ)
    (hp : ∀ i a, 0 ≤ probe i a ∧ probe i a ≤ 1) (i : I) (a : A) :
    |centeredFactor P t rival probe i a| ≤
      1 / |mean (P t) (probe i) - mean (P (rival i)) (probe i)| := by
  sorry

end

section

variable {T : Type u} {I : Type v} {A : Type w}
  [Fintype I] [DecidableEq I] [Fintype A]

theorem product_score_bound (g : I → A → ℝ) (C : I → ℝ)
    (hg : ∀ i a, |g i a| ≤ C i) (x : I → A) :
    |productScore g x| ≤ ∏ i, C i := by
  sorry

theorem conditional_score_bound (P : T → FiniteLaw A) (g : I → A → ℝ)
    (C : I → ℝ) (hg : ∀ i a, |g i a| ≤ C i) (state : I → T) :
    |conditionalScore P g state| ≤ ∏ i, C i := by
  sorry

end

section

variable {T : Type u} {I : Type v} {A : Type w}
  [DecidableEq T] [Fintype I] [DecidableEq I] [Fintype A]

theorem dual_expectation (P : T → FiniteLaw A) (t : T)
    (rival : I → T) (probe : I → A → ℝ)
    (hsep : ∀ i, mean (P t) (probe i) ≠ mean (P (rival i)) (probe i))
    (hcover : ∀ s, s ≠ t → ∃ i, rival i = s) (s : T) :
    (∑ x : I → A, emissionWeight P (fun _ => s) x *
      productScore (centeredFactor P t rival probe) x) = indicator s t := by
  sorry

end

section

variable {O : Type u} {T : Type v} {I : Type w} {A : Type z}
  [Fintype O] [DecidableEq T] [Fintype I] [DecidableEq I] [Fintype A]

theorem score_perturbation (W : FiniteLaw O) (P : T → FiniteLaw A)
    (initial : O → T) (state : O → I → T) (t : T) (g : I → A → ℝ)
    (B : ℝ) (hB : 0 ≤ B)
    (hdual : ∀ s, conditionalScore P g (fun _ => s) = indicator s t)
    (hbound : ∀ s : I → T, |conditionalScore P g s| ≤ B) :
    |observedScore W P state g - initialMass W initial t| ≤
      (B + 1) * changeMass W initial state := by
  sorry

theorem centered_score_perturbation (W : FiniteLaw O) (P : T → FiniteLaw A)
    (initial : O → T) (state : O → I → T) (t : T)
    (rival : I → T) (probe : I → A → ℝ)
    (hp : ∀ i a, 0 ≤ probe i a ∧ probe i a ≤ 1)
    (hsep : ∀ i, mean (P t) (probe i) ≠ mean (P (rival i)) (probe i))
    (hcover : ∀ s, s ≠ t → ∃ i, rival i = s) :
    |observedScore W P state (centeredFactor P t rival probe) - initialMass W initial t| ≤
      (scoreBound P t rival probe + 1) * changeMass W initial state := by
  sorry

theorem observable_l1_error {X : Type*} [Fintype X]
    (D Dhat f : X → ℝ) (B : ℝ) (hf : ∀ x, |f x| ≤ B) :
    |(∑ x, Dhat x * f x) - ∑ x, D x * f x| ≤
      B * ∑ x, |Dhat x - D x| := by
  sorry

theorem noisy_support_threshold (a ahat w m e eta : ℝ) (hm : 0 < m)
    (hgap : w = 0 ∨ m ≤ w) (herr : |a - w| ≤ e)
    (hdata : |ahat - a| ≤ eta) (he : e + eta < m / 2) :
    m / 2 < ahat ↔ 0 < w := by
  sorry

theorem support_threshold (a w m e : ℝ) (hm : 0 < m)
    (hgap : w = 0 ∨ m ≤ w) (herr : |a - w| ≤ e) (he : e < m / 2) :
    m / 2 < a ↔ 0 < w := by
  sorry

end

section

variable {J : Type u} [Fintype J] [DecidableEq J]

theorem heterogeneous_switch_budget (p : J → ℝ)
    (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) :
    1 - noSwitchMass p ≤ switchBudget p := by
  sorry

end

section

variable {S : Type u} {J : Type v} {T : Type w} {I : Type z}
  [Fintype S] [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq T]

theorem independent_change_budget (rho : FiniteLaw S) (p : J → ℝ)
    (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (W : FiniteLaw (S × (J → Bool)))
    (hW : ∀ s b, W.mass (s, b) = rho.mass s * switchMass p b)
    (label : S → T) (trace : S × (J → Bool) → I → T)
    (hzero : ∀ s i, trace (s, fun _ => false) i = label s) :
    changeMass W (fun o => label o.1) trace ≤ switchBudget p := by
  sorry

theorem independent_initial_mass (rho : FiniteLaw S) (p : J → ℝ)
    (W : FiniteLaw (S × (J → Bool)))
    (hW : ∀ s b, W.mass (s, b) = rho.mass s * switchMass p b)
    (label : S → T) (t : T) :
    initialMass W (fun o => label o.1) t = initialMass rho label t := by
  sorry

theorem independent_law_exists (rho : FiniteLaw S) (p : J → ℝ)
    (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) :
    ∃ W : FiniteLaw (S × (J → Bool)),
      ∀ s b, W.mass (s, b) = rho.mass s * switchMass p b := by
  sorry

theorem independent_change_exact (rho : FiniteLaw S) (p : J → ℝ)
    (W : FiniteLaw (S × (J → Bool)))
    (hW : ∀ s b, W.mass (s, b) = rho.mass s * switchMass p b)
    (label : S → T) (trace : S × (J → Bool) → I → T)
    (hzero : ∀ s i, trace (s, fun _ => false) i = label s) :
    changeMass W (fun o => label o.1) trace ≤ 1 - noSwitchMass p := by
  sorry

end

section

variable {S : Type u} [Fintype S] [Nonempty S]

theorem uniform_parent_choices (r : ℕ) :
    ∃ rho : FiniteLaw (Fin r → Bool), ∀ s, rho.mass s = 1 / (2 : ℝ) ^ r := by
  sorry

end

section

theorem xor_state_zero {r L : ℕ} (s : Fin r → Bool) (i : Fin L) :
    xorState (s, fun _ => false) i = s := by
  sorry

theorem vertex_switch_budget {r L : ℕ} (p : Fin r → ℝ) :
    switchBudget (vertexSwitchProbability (L := L) p) =
      ((L - 1 : ℕ) : ℝ) * ∑ v, p v := by
  sorry

theorem rm_support_recovery {r R L : ℕ} {T : Type u} {A : Type v}
    [DecidableEq T] [Fintype A]
    (hr : r ≤ R)
    (rho : FiniteLaw (Fin r → Bool))
    (hrho : ∀ s, rho.mass s = 1 / (2 : ℝ) ^ r)
    (p : Fin r → ℝ) (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1)
    (W : FiniteLaw ((Fin r → Bool) × ((Fin (L - 1) × Fin r) → Bool)))
    (hW : ∀ s b, W.mass (s, b) =
      rho.mass s * switchMass (vertexSwitchProbability (L := L) p) b)
    (label : (Fin r → Bool) → T) (P : T → FiniteLaw A)
    (t : T) (rival : Fin L → T) (probe : Fin L → A → ℝ)
    (hprobe : ∀ i a, 0 ≤ probe i a ∧ probe i a ≤ 1)
    (hsep : ∀ i, mean (P t) (probe i) ≠ mean (P (rival i)) (probe i))
    (hcover : ∀ s, s ≠ t → ∃ i, rival i = s)
    (hsmall : (scoreBound P t rival probe + 1) *
        (((L - 1 : ℕ) : ℝ) * ∑ v, p v) < (1 / (2 : ℝ) ^ R) / 2) :
    (1 / (2 : ℝ) ^ R) / 2 <
        observedScore W P (fun o i => label (xorState o i))
          (centeredFactor P t rival probe) ↔
      ∃ s, label s = t := by
  sorry

theorem vertex_no_switch {r L : ℕ} (p : Fin r → ℝ) :
    noSwitchMass (vertexSwitchProbability (L := L) p) = (∏ i, (1 - p i)) ^ (L-1) := by
  sorry

theorem rm_exact {r R L : ℕ} {T : Type u} {A : Type v}
    [DecidableEq T] [Fintype A]
    (hr : r ≤ R)
    (rho : FiniteLaw (Fin r → Bool))
    (hrho : ∀ s, rho.mass s = 1 / (2 : ℝ) ^ r)
    (p : Fin r → ℝ)
    (W : FiniteLaw ((Fin r → Bool) × ((Fin (L - 1) × Fin r) → Bool)))
    (hW : ∀ s b, W.mass (s, b) =
      rho.mass s * switchMass (vertexSwitchProbability (L := L) p) b)
    (label : (Fin r → Bool) → T) (P : T → FiniteLaw A)
    (t : T) (rival : Fin L → T) (probe : Fin L → A → ℝ)
    (hprobe : ∀ i a, 0 ≤ probe i a ∧ probe i a ≤ 1)
    (hsep : ∀ i, mean (P t) (probe i) ≠ mean (P (rival i)) (probe i))
    (hcover : ∀ s, s ≠ t → ∃ i, rival i = s)
    (hsmall : (scoreBound P t rival probe + 1) *
        (1 - (∏ i, (1 - p i)) ^ (L-1)) < (1 / (2 : ℝ) ^ R) / 2) :
    (1 / (2 : ℝ) ^ R) / 2 <
        observedScore W P (fun o i => label (xorState o i))
          (centeredFactor P t rival probe) ↔
      ∃ s, label s = t := by
  sorry

end

section

variable {I : Type u} [Fintype I] [DecidableEq I]

theorem cube_transition_mask (p : I → ℝ) (x y : I → Bool) :
    cubeTransition p x y = switchMass p (fun i => Bool.xor (x i) (y i)) := by
  sorry

theorem cube_transition_square (p : I → ℝ) (x y : I → Bool) :
    matrixSquare (cubeTransition p) x y =
      cubeTransition (fun i => squaredRate (p i)) x y := by
  sorry

end

section

theorem squared_rate_range (p : ℝ) (hp : 0 < p ∧ p < 1) (hh : p ≠ 1 / 2) :
    0 < squaredRate p ∧ squaredRate p < 1 / 2 := by
  sorry

end

section

variable {I : Type u} [Fintype I] [DecidableEq I]

theorem cube_interval_le (p : I → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1 / 2)
    (x y z : I → Bool) :
    cubeTransition p x z * cubeTransition p z y ≤
      cubeTransition p x x * cubeTransition p x y := by
  sorry

theorem cube_interval_iff (p : I → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1 / 2)
    (x y z : I → Bool) :
    cubeTransition p x z * cubeTransition p z y =
        cubeTransition p x x * cubeTransition p x y ↔ cubeBetween x y z := by
  sorry

theorem square_edge_iff (p : I → ℝ)
    (hp : ∀ i, 0 < p i ∧ p i < 1) (hh : ∀ i, p i ≠ 1 / 2)
    (x y : I → Bool) :
    matrixEdge (matrixSquare (cubeTransition p)) x y ↔ ∃ i, y = cubeFlip x i := by
  sorry

theorem cube_flip_injective (x : I → Bool) : Function.Injective (cubeFlip x) := by
  sorry

theorem square_coordinate_test (p : I → ℝ)
    (hp : ∀ i, 0 < p i ∧ p i < 1) (hh : ∀ i, p i ≠ 1 / 2)
    (x y : I → Bool) (i : I) :
    matrixSquare (cubeTransition p) x (cubeFlip x i) *
        matrixSquare (cubeTransition p) (cubeFlip x i) y =
      matrixSquare (cubeTransition p) x x * matrixSquare (cubeTransition p) x y ↔
      x i ≠ y i := by
  sorry

theorem edge_rate_recovers (p : I → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1)
    (x : I → Bool) (i : I) : edgeRate (cubeTransition p) x (cubeFlip x i) = p i := by
  sorry

end

section

variable {I : Type u} {J : Type v} [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]

theorem switching_cube_iff (p : I → ℝ) (q : J → ℝ)
    (hp : ∀ i, 0 < p i ∧ p i < 1) (hq : ∀ j, 0 < q j ∧ q j < 1)
    (hph : ∀ i, p i ≠ 1 / 2) (hqh : ∀ j, q j ≠ 1 / 2)
    (e : (I → Bool) ≃ (J → Bool)) :
    (∀ x y, cubeTransition p x y = cubeTransition q (e x) (e y)) ↔
      ∃ sigma : I ≃ J, (∀ i, p i = q (sigma i)) ∧
        ∀ y i, e y (sigma i) = Bool.xor (e (fun _ => false) (sigma i)) (y i) := by
  sorry

theorem switching_rates_identifiable (p : I → ℝ) (q : J → ℝ)
    (hp : ∀ i, 0 < p i ∧ p i < 1) (hq : ∀ j, 0 < q j ∧ q j < 1)
    (hph : ∀ i, p i ≠ 1 / 2) (hqh : ∀ j, q j ≠ 1 / 2)
    (e : (I → Bool) ≃ (J → Bool))
    (he : ∀ x y, cubeTransition p x y = cubeTransition q (e x) (e y)) :
    ∃ sigma : I ≃ J, ∀ i, p i = q (sigma i) := by
  sorry

theorem half_kernel_formula (p : I → ℝ) (x y : (I → Bool) × (J → Bool)) :
    halfKernel p x y = cubeTransition p x.1 y.1 / (2 : ℝ) ^ Fintype.card J := by
  sorry

theorem half_rows_iff (p : I → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1)
    (hh : ∀ i, p i ≠ 1 / 2) (x y : (I → Bool) × (J → Bool)) :
    sameTransitionRow (halfKernel p) x y ↔ x.1 = y.1 := by
  sorry

theorem half_class_size (p : I → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1)
    (hh : ∀ i, p i ≠ 1 / 2) (x : (I → Bool) × (J → Bool)) :
    Fintype.card {y : (I → Bool) × (J → Bool) // sameTransitionRow (halfKernel p) x y} =
      2 ^ Fintype.card J := by
  sorry

theorem half_aggregate (p : I → ℝ) (x y : I → Bool) (a : J → Bool) :
    (∑ b : J → Bool, halfKernel p (x, a) (y, b)) = cubeTransition p x y := by
  sorry

end

section

variable {I : Type u} {J : Type v} {I' : Type w} {J' : Type z}
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype I'] [DecidableEq I'] [Fintype J'] [DecidableEq J']

theorem all_interior_rates_identifiable (p : I → ℝ) (q : I' → ℝ)
    (hp : ∀ i, 0 < p i ∧ p i < 1) (hq : ∀ i, 0 < q i ∧ q i < 1)
    (hph : ∀ i, p i ≠ 1 / 2) (hqh : ∀ i, q i ≠ 1 / 2)
    (e : ((I → Bool) × (J → Bool)) ≃ ((I' → Bool) × (J' → Bool)))
    (he : ∀ x y, halfKernel p x y = halfKernel q (e x) (e y)) :
    (Fintype.card J = Fintype.card J') ∧
      ∃ sigma : I ≃ I', ∀ i, p i = q (sigma i) := by
  sorry

end

section

theorem shear_involutive : Function.Involutive shearBits := by
  sorry

theorem boundary_kernels_conjugate (x y : Bool → Bool) :
    cubeTransition boundaryFrozenRates x y =
      cubeTransition boundaryFlippingRates (shearBits x) (shearBits y) := by
  sorry

theorem boundary_rates_not_equivalent :
    ¬ ∃ sigma : Bool ≃ Bool, ∀ i, boundaryFrozenRates i = boundaryFlippingRates (sigma i) := by
  sorry

end

end IndependentSwitchingChallenge
