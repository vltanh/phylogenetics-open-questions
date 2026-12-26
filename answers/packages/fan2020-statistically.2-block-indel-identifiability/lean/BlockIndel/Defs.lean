import Mathlib

/-!
Finite-event countable-state models.  A packet is a finite signed measure written
as a list; repeated states are permitted and are combined by `coefficient`.
`Transition` states the usual stochastic-semigroup and backward-Kolmogorov
properties of the transition function of an event generator.  It does not assume
identifiability, analyticity, a moment inverse, or a derivative growth bound.
-/

-- BEGIN SHARED DEFINITIONS
noncomputable section

namespace BlockIndel


open Set Filter
open scoped Topology

abbrev Packet (S : Type*) := List (S × ℝ)

def evaluate {S : Type*} (v : Packet S) (f : S → ℝ) : ℝ :=
  (v.map fun x => x.2 * f x.1).sum

def variation {S : Type*} (v : Packet S) : ℝ :=
  (v.map fun x => |x.2|).sum

def scale {S : Type*} (c : ℝ) (v : Packet S) : Packet S :=
  v.map fun x => (x.1, c * x.2)

def BoundedBy {S : Type*} (height : S → ℕ) (M : ℕ) (v : Packet S) : Prop :=
  ∀ x ∈ v, height x.1 ≤ M

def coefficient {S : Type*} [DecidableEq S] (v : Packet S) (y : S) : ℝ :=
  evaluate v fun x => if x = y then 1 else 0

structure EventGenerator (S : Type*) where
  height : S → ℕ
  events : S → Packet S
  rate_nonneg : ∀ x e, e ∈ events x → 0 ≤ e.2

def EventGenerator.rate {S : Type*} (G : EventGenerator S) (x : S) : ℝ :=
  ((G.events x).map Prod.snd).sum

def EventGenerator.row {S : Type*} (G : EventGenerator S) (x : S) : Packet S :=
  (x, -G.rate x) :: G.events x

def step {S : Type*} (Q : S → Packet S) (v : Packet S) : Packet S :=
  v.flatMap fun x => scale x.2 (Q x.1)

def powers {S : Type*} (Q : S → Packet S) (v : Packet S) : ℕ → Packet S
  | 0 => v
  | k + 1 => step Q (powers Q v k)

def Growth {S : Type*} (G : EventGenerator S) (C : ℝ) (B : ℕ) : Prop :=
  0 < C ∧
  (∀ x, G.rate x ≤ C * (1 + (G.height x : ℝ))) ∧
  (∀ x e, e ∈ G.events x → G.height e.1 ≤ G.height x + B)

def growthProduct (C : ℝ) (M B : ℕ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => growthProduct C M B k * (2 * C * (1 + (M : ℝ) + (k : ℝ) * B))

def derivativeScale (C : ℝ) (M B : ℕ) : ℝ :=
  2 * C * ((M : ℝ) + B + 1)

structure Transition {S : Type*} [DecidableEq S] (G : EventGenerator S) where
  p : ℝ → S → S → ℝ
  nonneg : ∀ t, 0 ≤ t → ∀ x y, 0 ≤ p t x y
  row_sum : ∀ t, 0 ≤ t → ∀ x, HasSum (p t x) 1
  initial : ∀ x y, p 0 x y = if x = y then 1 else 0
  continuous_zero : ∀ x y, ContinuousWithinAt (fun t => p t x y) (Ici 0) 0
  chapman : ∀ t s, 0 ≤ t → 0 ≤ s → ∀ x y,
    p (t + s) x y = ∑' z, p t x z * p s z y
  backward : ∀ t, 0 < t → ∀ x y,
    HasDerivAt (fun u => p u x y)
      (evaluate (G.row x) (fun z => p t z y)) t

def evolve {S : Type*} [DecidableEq S] {G : EventGenerator S}
    (P : Transition G) (v : Packet S) (t : ℝ) (y : S) : ℝ :=
  evaluate v fun x => P.p t x y

end BlockIndel
-- END SHARED DEFINITIONS
