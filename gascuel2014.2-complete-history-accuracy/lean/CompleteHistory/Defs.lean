import Mathlib

/-! Source-reviewed draft. No compilation or kernel replay has been performed. -/

-- BEGIN SHARED DEFINITIONS
namespace CompleteHistory

open scoped BigOperators
noncomputable section

inductive Tree where
  | leaf
  | fork (left right : Tree)
  deriving DecidableEq

def leaves : Tree → ℕ
  | .leaf => 1
  | .fork l r => leaves l + leaves r

def edgeCount : Tree → ℕ
  | .leaf => 0
  | .fork l r => edgeCount l + edgeCount r + 2

/-- Observed states, one Boolean at each leaf. -/
def Obs : Tree → Type
  | .leaf => Bool
  | .fork l r => Obs l × Obs r

/-- Hidden states at every internal vertex, including the degree-two root. -/
def Ext : Tree → Type
  | .leaf => PUnit
  | .fork l r => Bool × Ext l × Ext r

instance obsFintype (T : Tree) : Fintype (Obs T) := by
  induction T with
  | leaf => exact inferInstanceAs (Fintype Bool)
  | fork l r il ir =>
      letI := il
      letI := ir
      exact inferInstanceAs (Fintype (Obs l × Obs r))

instance extFintype (T : Tree) : Fintype (Ext T) := by
  induction T with
  | leaf => exact inferInstanceAs (Fintype PUnit)
  | fork l r il ir =>
      letI := il
      letI := ir
      exact inferInstanceAs (Fintype (Bool × Ext l × Ext r))

def rootState : (T : Tree) → Obs T → Ext T → Bool
  | .leaf, o, _ => o
  | .fork _ _, _, h => h.1

def different (a b : Bool) : ℕ := if a = b then 0 else 1

def changes : (T : Tree) → Obs T → Ext T → ℕ
  | .leaf, _, _ => 0
  | .fork l r, o, h =>
      changes l o.1 h.2.1 + changes r o.2 h.2.2 +
      different h.1 (rootState l o.1 h.2.1) +
      different h.1 (rootState r o.2 h.2.2)

/-- A Boolean for each edge: endpoint disagreement, not a mutation-event count. -/
def EdgeRecord : Tree → Type
  | .leaf => PUnit
  | .fork l r => (Bool × Bool) × EdgeRecord l × EdgeRecord r

instance edgeRecordFintype (T : Tree) : Fintype (EdgeRecord T) := by
  induction T with
  | leaf => exact inferInstanceAs (Fintype PUnit)
  | fork l r il ir =>
      letI := il
      letI := ir
      exact inferInstanceAs (Fintype ((Bool × Bool) × EdgeRecord l × EdgeRecord r))

def edgeRecord : (T : Tree) → Obs T → Ext T → EdgeRecord T
  | .leaf, _, _ => PUnit.unit
  | .fork l r, o, h =>
      ((Bool.xor h.1 (rootState l o.1 h.2.1), Bool.xor h.1 (rootState r o.2 h.2.2)),
        edgeRecord l o.1 h.2.1, edgeRecord r o.2 h.2.2)

def edgeWeight (p : ℝ) (a b : Bool) : ℝ := if a = b then 1 - p else p

/-- Product of the transition probabilities on all edges. -/
def rawMass (p : ℝ) : (T : Tree) → Obs T → Ext T → ℝ
  | .leaf, _, _ => 1
  | .fork l r, o, h =>
      rawMass p l o.1 h.2.1 * rawMass p r o.2 h.2.2 *
      edgeWeight p h.1 (rootState l o.1 h.2.1) *
      edgeWeight p h.1 (rootState r o.2 h.2.2)

/-- Uniform root prior times the product of transitions. -/
def jointMass (p : ℝ) (T : Tree) (o : Obs T) (h : Ext T) : ℝ :=
  rawMass p T o h / 2

def success (p : ℝ) (T : Tree) (decoder : (o : Obs T) → Ext T) : ℝ :=
  ∑ o, jointMass p T o (decoder o)

def randomizedSuccess (p : ℝ) (T : Tree)
    (weights : (o : Obs T) → Ext T → ℝ) : ℝ :=
  ∑ o, ∑ h, weights o h * jointMass p T o h

def edgeSuccess (p : ℝ) (T : Tree) (decoder : Obs T → EdgeRecord T) : ℝ := by
  classical
  exact ∑ o, ∑ h, if edgeRecord T o h = decoder o then jointMass p T o h else 0

def randomizedEdgeSuccess (p : ℝ) (T : Tree)
    (weights : Obs T → EdgeRecord T → ℝ) : ℝ := by
  classical
  exact ∑ o, ∑ record, weights o record *
    (∑ h, if edgeRecord T o h = record then jointMass p T o h else 0)

inductive RootSet where
  | zero | one | both
  deriving DecidableEq, Fintype

def permits : RootSet → Bool → Prop
  | .zero, b => b = false
  | .one, b => b = true
  | .both, _ => True

instance permitsDecidable (S : RootSet) (b : Bool) : Decidable (permits S b) := by
  cases S <;> simp only [permits] <;> infer_instance

def outside (S : RootSet) (b : Bool) : ℕ := if permits S b then 0 else 1

def chooseRoot : RootSet → Bool → Bool
  | .zero, _ => false
  | .one, _ => true
  | .both, b => b

def joinRoot : RootSet → RootSet → RootSet
  | .zero, .one | .one, .zero => .both
  | .zero, _ | _, .zero => .zero
  | .one, _ | _, .one => .one
  | .both, .both => .both

def joinCost : RootSet → RootSet → ℕ
  | .zero, .one | .one, .zero => 1
  | _, _ => 0

def fitchSet : (T : Tree) → Obs T → RootSet
  | .leaf, false => .zero
  | .leaf, true => .one
  | .fork l r, o => joinRoot (fitchSet l o.1) (fitchSet r o.2)

def fitchScore : (T : Tree) → Obs T → ℕ
  | .leaf, _ => 0
  | .fork l r, o => fitchScore l o.1 + fitchScore r o.2 +
      joinCost (fitchSet l o.1) (fitchSet r o.2)

def scoreMass (p : ℝ) (T : Tree) (o : Obs T) : ℝ :=
  (1 - p) ^ edgeCount T / 2 * (p / (1 - p)) ^ fitchScore T o

def bayesValue (p : ℝ) (T : Tree) : ℝ := ∑ o, scoreMass p T o

def histogram (t : ℝ) (T : Tree) (s : RootSet) : ℝ :=
  ∑ o : Obs T, if fitchSet T o = s then t ^ fitchScore T o else 0

def combine (t : ℝ) (x y : ℝ × ℝ) : ℝ × ℝ :=
  (x.1 * y.1 + x.1 * y.2 + x.2 * y.1,
   x.2 * y.2 + 2 * t * x.1 * y.1)

def pairFold (t : ℝ) : Tree → ℝ × ℝ
  | .leaf => (1, 0)
  | .fork l r => combine t (pairFold t l) (pairFold t r)

def pairPower (t : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 1)
  | k + 1 => combine t (pairPower t k) (1, 0)

def scorePolynomial (t : ℝ) (n : ℕ) : ℝ :=
  2 * (pairPower t n).1 + (pairPower t n).2

def coeffA (p : ℝ) : ℝ := (1 - p) ^ 2
def coeffB (p : ℝ) : ℝ := 2 * p * (1 - p) ^ 3

/-- Index k corresponds to k+1 observed leaves. -/
def accuracy (p : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1 - p
  | k + 2 => coeffA p * accuracy p (k + 1) + coeffB p * accuracy p k

def root (p : ℝ) : ℝ :=
  (coeffA p + Real.sqrt ((coeffA p) ^ 2 + 4 * coeffB p)) / 2

end
end CompleteHistory
-- END SHARED DEFINITIONS
