module

public import Mathlib

@[expose] public section


/-! Exact finite-graph definitions.  `resistance` is Kirchhoff's weighted
two-forest quotient. Its standard equivalence with the voltage definition is
credited background, not a new formalized matrix-tree theorem. -/
noncomputable section
open Finset SimpleGraph
open scoped BigOperators

-- BEGIN SHARED DEFINITIONS
namespace ResistanceKalmanson

variable {V : Type*} [Fintype V] [DecidableEq V]
attribute [local instance] Classical.propDecidable

def trees (G : SimpleGraph V) : Finset (SimpleGraph V) := by
  classical
  exact Finset.univ.filter fun T => T ≤ G ∧ T.IsTree

def twoForests (G : SimpleGraph V) : Finset (SimpleGraph V) := by
  classical
  exact Finset.univ.filter fun F =>
    F ≤ G ∧ F.IsAcyclic ∧ Nat.card F.ConnectedComponent = 2

def weight (F : SimpleGraph V) (w : Sym2 V → ℝ) : ℝ := by
  classical
  exact ∏ e ∈ F.edgeFinset, w e

def separated (F : SimpleGraph V) (x y : V) : ℝ := by
  classical
  exact if F.Reachable x y then 0 else 1

/-- Pairing `a b | c d`, with the two pairs in different components. -/
def pairing (F : SimpleGraph V) (a b c d : V) : Prop :=
  F.Reachable a b ∧ F.Reachable c d ∧ ¬F.Reachable a c

def treeMass (G : SimpleGraph V) (w : Sym2 V → ℝ) : ℝ :=
  ∑ T ∈ trees G, weight T w

def separationMass (G : SimpleGraph V) (w : Sym2 V → ℝ) (x y : V) : ℝ :=
  ∑ F ∈ twoForests G, weight F w * separated F x y

def pairingMass (G : SimpleGraph V) (w : Sym2 V → ℝ) (a b c d : V) : ℝ := by
  classical
  exact ∑ F ∈ twoForests G, if pairing F a b c d then weight F w else 0

def resistance (G : SimpleGraph V) (w : Sym2 V → ℝ) (x y : V) : ℝ :=
  separationMass G w x y / treeMass G w

def PositiveWeights (G : SimpleGraph V) (w : Sym2 V → ℝ) : Prop :=
  ∀ e ∈ G.edgeFinset, 0 < w e

def witnessWeight (F : SimpleGraph V) (ε : ℝ) (e : Sym2 V) : ℝ := by
  classical
  exact if e ∈ F.edgeFinset then 1 else ε

def witnessEpsilon (G : SimpleGraph V) : ℝ :=
  1 / ((2 : ℝ) ^ G.edgeFinset.card + 1)

def quartetKalmanson (D : V → V → ℝ) (a b c d : V) : Prop :=
  D a b + D c d ≤ D a c + D b d ∧
    D a d + D b c ≤ D a c + D b d

/-- The walks need not be simple: loop erasure preserves disjoint support. -/
def HasLinkage (G : SimpleGraph V) (a c b d : V) : Prop :=
  ∃ (p : G.Walk a c) (q : G.Walk b d),
    Disjoint (p.support.toFinset) (q.support.toFinset)

def cutGraph (G : SimpleGraph V) (s : V → Bool) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ s x = s y
  symm := ⟨by
    intro x y h
    exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    intro x h
    exact G.loopless.irrefl x h.1⟩

def ConnectedCut (G : SimpleGraph V) (s : V → Bool) : Prop :=
  Function.Surjective s ∧
    ∀ x y, (cutGraph G s).Reachable x y ↔ s x = s y

def HasCrossingCut (G : SimpleGraph V) (a b c d : V) : Prop :=
  ∃ s : V → Bool, ConnectedCut G s ∧
    s a = s c ∧ s b = s d ∧ s a ≠ s b

def KalmansonOrder {n : ℕ} (D : V → V → ℝ) (t : Fin n → V) : Prop :=
  ∀ i j k l, i < j → j < k → k < l →
    quartetKalmanson D (t i) (t j) (t k) (t l)

def NoCrossingLinkage {n : ℕ} (G : SimpleGraph V) (t : Fin n → V) : Prop :=
  ∀ i j k l, i < j → j < k → k < l →
    ¬HasLinkage G (t i) (t k) (t j) (t l)

end ResistanceKalmanson
-- END SHARED DEFINITIONS
