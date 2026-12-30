module

public import LinkedConcordance.Defs

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace LinkedConcordance


variable {V H : Type*} {n k : ℕ}

def blank (n k : ℕ) : Pattern n k := fun _ _ => false

def shift (y d : Pattern n k) : Pattern n k := fun j i => y j i ^^ d j i

def flat (n : ℕ) (r : Fin k → Sign) : Pattern n k := fun j _ => r j

def fair (y : Pattern n k) : ℝ :=
  ((2 : ℝ) ^ k)⁻¹ * ∑ r : Fin k → Bool, if y = flat n r then 1 else 0

abbrev Distribution (V : Type*) (n k : ℕ) := V × Pattern n k → ℝ

def transform (f : Distribution V n k) (a : Mask n k) (u : V) : ℝ :=
  ∑ y, f (u, y) * character a y

def Transient [Fintype V] [DecidableEq V] (p : Matrix V V ℝ) : Prop :=
  ∃ b : ℕ, ∃ r : ℝ, r < 1 ∧ ∀ i, ∑ j, (p ^ b) i j ≤ r

def solve [Fintype V] (p : Matrix V V ℝ) (g : V → ℝ) : V → ℝ := by
  classical
  exact if h : ∃ f : V → ℝ, ∀ i, f i = g i + ∑ j, p i j * f j then h.choose else 0

inductive Duration
| fixed (x : ℝ) (nonneg : 0 ≤ x)
| geometric (q : ℝ) (nonneg : 0 ≤ q) (lt_one : q < 1)

def Duration.weight (d : Duration) (a : ℕ) : ℝ :=
  match d with
  | .fixed x _ => poissonTerm x a
  | .geometric q _ _ => (1 - q) * q ^ a

def Duration.action [Fintype V] [DecidableEq V] (d : Duration)
    (p : Matrix V V ℝ) (g : V → ℝ) : V → ℝ :=
  match d with
  | .fixed x _ => (Matrix.of (epochEntry (p - 1) x)).mulVec g
  | .geometric q _ _ => solve (q • p) (fun u => (1 - q) * g u)

structure Chain (V : Type*) [Fintype V] (n k : ℕ) where
  graph : Matrix V V ℝ
  flip : V → Pattern n k → ℝ
  stochastic : substochastic graph
  nonnegative : ∀ i y, 0 ≤ flip i y
  stay : ∀ i, 2 * ∑ y, flip i y ≤ graph i i

variable [Fintype V] [DecidableEq V]

def Chain.moves (c : Chain V n k) (u v : V) (d : Pattern n k) : ℝ :=
  (if d = blank n k then c.graph u v else 0) +
    if u = v then c.flip u d - (if d = blank n k then ∑ e, c.flip u e else 0) else 0

def Chain.full (c : Chain V n k) : Matrix (V × Pattern n k) (V × Pattern n k) ℝ :=
  Matrix.of fun i j => c.moves i.1 j.1 (shift i.2 j.2)

def Chain.spectral (c : Chain V n k) (a : Mask n k) : Matrix V V ℝ :=
  Matrix.of fun u v => ∑ d, c.moves u v d * character a d

structure Root (V H : Type*) [Fintype V] (n k : ℕ) where
  chain : Chain V n k
  terminal : V → Bool
  mark : V → H
  mass : ∀ u, ∑ v, chain.graph u v = if terminal u then 0 else 1
  rank : V → ℕ
  progress : ∀ u, terminal u = false → ∃ v, 0 < chain.graph u v ∧ rank v < rank u

structure Epoch (V : Type*) [Fintype V] (n k : ℕ) where
  chain : Chain V n k
  mass : ∀ u, ∑ v, chain.graph u v = 1
  duration : Duration
  relabel : V → V

def Epoch.run (e : Epoch V n k) (f : Distribution V n k) : Distribution V n k :=
  e.duration.action e.chain.full (fun z => f (e.relabel z.1, z.2))

def Epoch.runMask (e : Epoch V n k) (a : Mask n k) (f : V → ℝ) : V → ℝ :=
  e.duration.action (e.chain.spectral a) (fun u => f (e.relabel u))

variable [DecidableEq H]

def Root.payoff (r : Root V H n k) (h : H) (u : V) : ℝ :=
  if r.terminal u ∧ r.mark u = h then 1 else 0

def Root.law (r : Root V H n k) (h : H) : Distribution V n k :=
  solve r.chain.full (fun z => r.payoff h z.1 * fair z.2)

def Root.score (r : Root V H n k) (a : Mask n k) (h : H) : V → ℝ :=
  solve (r.chain.spectral a) (r.payoff h)

def jointLaw (r : Root V H n k) (es : List (Epoch V n k)) (u : V)
    (y : Pattern n k) (h : H) : ℝ :=
  (es.foldr Epoch.run (r.law h)) (u, y)

def score (r : Root V H n k) (es : List (Epoch V n k)) (u : V)
    (a : Mask n k) (h : H) : ℝ :=
  (es.foldr (fun e => e.runMask a) (r.score a h)) u

end LinkedConcordance
