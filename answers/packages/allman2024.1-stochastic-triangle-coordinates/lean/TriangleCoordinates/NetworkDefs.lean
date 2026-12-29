module

public import TriangleCoordinates.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

@[expose] public section
namespace TriangleCoordinates

noncomputable section

inductive Port where
  | A | B | C

@[ext] structure Core where
  g : ℝ
  x : ℝ
  h₁ : ℝ
  h₂ : ℝ

@[ext] structure Ratios where
  ab : ℝ
  ac : ℝ
  bc : ℝ

def valid (q : Core) : Prop :=
  0 < q.g ∧ q.g < 1 ∧ 0 < q.x ∧ q.x < 1 ∧
  0 < q.h₁ ∧ q.h₁ ≤ 1 ∧ 0 < q.h₂ ∧ q.h₂ ≤ 1

def attach (q : Core) (l : Port → ℝ) : Parameters :=
  ⟨q.g,q.x,l .A,l .B,l .C,q.h₁,q.h₂⟩

def core (p : Parameters) : Core := ⟨p.g,p.x,p.h₁,p.h₂⟩

def leg (p : Parameters) : Port → ℝ
  | .A => p.l₁
  | .B => p.l₂
  | .C => p.l₃

/-- The entries for a repeated block with its incident scale set to one. -/
def gain (q : Core) : Port → ℝ
  | .A => q.g^2*q.h₁ + q.g*(1-q.g)*(3-q.x) + (1-q.g)^2*q.h₂
  | .B => q.g + (1-q.g)*q.x
  | .C => 1-q.g + q.g*q.x

def normalized (q : Core) : Parameters := attach q (fun t => (gain q t)⁻¹)

def ratios (q : Core) : Ratios :=
  let o := observe (normalized q)
  ⟨o.a,o.e,o.f⟩

def unitObs (s : Ratios) : Coordinates := ⟨s.ab,1,1,1,s.ac,s.bc⟩

def scaleObs (s : Ratios) (w : Port → ℝ) : Coordinates :=
  ⟨w .A*w .B*s.ab,w .A,w .B,w .C,w .A*w .C*s.ac,w .B*w .C*s.bc⟩

def admissible (s : Ratios) (r : ℝ) : Prop :=
  Regular (unitObs s) ∧ Allowed (unitObs s) r

def liftCore (s : Ratios) (r : ℝ) : Core := core (recover (unitObs s) r)

def shift (q : Core) : ℝ := radius (normalized q)

/-- The affine change of coordinates to the conditional probabilities of
Proposition 12, in their published order. -/
def ports (o : Coordinates) : Coordinates :=
  ⟨1-o.d,1-o.e,1-o.f,o.c/3,o.b/3,o.a/3⟩

/-- A cut edge touches one selected triangle or connects a pair of them. -/
structure Wiring (I E : Type) where
  first : E → I × Port
  second : E → Option (I × Port)
  unique : Function.Injective first
  disjoint : ∀ e f, second e ≠ some (first f)

def join {I E : Type} (w : Wiring I E) (v : I → Port → ℝ) (e : E) : ℝ :=
  v (w.first e).1 (w.first e).2 *
    match w.second e with
    | none => 1
    | some t => v t.1 t.2

@[ext] structure Config (I E : Type) where
  cycle : I → Core
  edge : E → ℝ

@[ext] structure Search (I E : Type) where
  shape : I → Ratios
  weight : E → ℝ

def stochasticNetwork {I E : Type} (p : Config I E) : Prop :=
  (∀ i, valid (p.cycle i)) ∧ ∀ e, 0 < p.edge e ∧ p.edge e < 1

def capacity {I E : Type} (w : Wiring I E) (q : I → Core) : E → ℝ :=
  join w (fun i => gain (q i))

def project {I E : Type} (w : Wiring I E) (p : Config I E) : Search I E :=
  ⟨fun i => ratios (p.cycle i), fun e => p.edge e * capacity w p.cycle e⟩

def candidate {I E : Type} (s : Search I E) (r : I → ℝ) (i : I) : Core :=
  liftCore (s.shape i) (r i)

def accepts {I E : Type} (w : Wiring I E) (s : Search I E) (r : I → ℝ) : Prop :=
  (∀ i, admissible (s.shape i) (r i)) ∧
  ∀ e, 0 < s.weight e ∧ s.weight e < capacity w (candidate s r) e

def decode {I E : Type} (w : Wiring I E) (s : Search I E) (r : I → ℝ) : Config I E :=
  ⟨candidate s r, fun e => s.weight e / capacity w (candidate s r) e⟩

def shifts {I E : Type} (p : Config I E) (i : I) : ℝ := shift (p.cycle i)

def assemble {I E : Type} (w : Wiring I E) (p : I → Parameters) : Config I E :=
  ⟨fun i => core (p i), join w (fun i => leg (p i))⟩

/-- Single-cycle factorization on formal edge variables. The edge probability
on a shared cut is the product of its two local factors. -/
def factors {I E Z : Type} (w : Wiring I E) (cf : Config I E → Z) : Prop :=
  ∀ (i : I) (p q : I → Parameters), (∀ j, j ≠ i → p j = q j) →
    ports (observe (p i)) = ports (observe (q i)) →
    cf (assemble w p) = cf (assemble w q)

/-- The choice of a feasible certificate affects only the lift. -/
def reduced {I E Z : Type} (w : Wiring I E) (cf : Config I E → Z)
    (s : Search I E) (hs : ∃ r, accepts w s r) : Z :=
  cf (decode w s (Classical.choose hs))

/-- A parent's incident score is multiplied by a child score. Zero supplies
the empty-subtree convention for the supremum. -/
def message {X : Type} (ok : X → Prop) (score : X → ℝ) : ℝ :=
  sSup {z : ℝ | z = 0 ∨ ∃ x, ok x ∧ score x = z}

end

end TriangleCoordinates
