import Mathlib

namespace JoinSupport
open scoped BigOperators

structure Histories (J H T : Type*) where
  depth : ℕ
  moves : H → List J
  terminal : H → T
  commonLength : ∀ h, (moves h).length = depth
  recordedMoves : Function.Injective moves

variable {J H T : Type*} [DecidableEq J] [Fintype J] [Fintype H]
  [DecidableEq T] [Fintype T]

def prefixSet (G : Histories J H T) (p : List J) : Finset H :=
  Finset.univ.filter fun h => (G.moves h).take p.length = p

def completions (G : Histories J H T) (p : List J) (t : T) : ℕ :=
  ((prefixSet G p).filter fun h => G.terminal h = t).card

def rate (G : Histories J H T) (w : T → ℚ) (t : T) : ℚ :=
  w t / (completions G [] t : ℚ)

def reach (G : Histories J H T) : Finset T :=
  Finset.univ.filter fun t => 0 < completions G [] t

def prefixMass (G : Histories J H T) (w : T → ℚ) (p : List J) : ℚ :=
  ∑ t ∈ reach G, rate G w t * (completions G p t : ℚ)

def reachableWeight (G : Histories J H T) (w : T → ℚ) : ℚ :=
  ∑ t ∈ reach G, w t

def historyProbability (G : Histories J H T) (w : T → ℚ) :
    List J → List J → ℚ
  | _, [] => 1
  | p, j :: js =>
    (prefixMass G w (p ++ [j]) / prefixMass G w p) *
      historyProbability G w (p ++ [j]) js

def totalVariation (p q : T → ℚ) : ℚ :=
  (∑ t, |p t - q t|) / 2

def normalize (w : T → ℚ) (allowed : Finset T) (t : T) : ℚ :=
  if t ∈ allowed then w t / (∑ a ∈ allowed, w a) else 0

variable {V : Type*} [DecidableEq V] [Fintype V]

def neighbors (G : SimpleGraph V) [DecidableRel G.Adj] (r : Finset V) (v : V) :
    Finset V :=
  r.filter (G.Adj v)

/-- Terminal-only pruning removes a leaf until the chosen center stands alone. -/
def rootedDelete (G : SimpleGraph V) [DecidableRel G.Adj] (c : V) :
    ℕ → Finset V → ℕ
  | 0, r => if r = {c} then 1 else 0
  | k + 1, r =>
    if r = {c} then 1 else
      ∑ v ∈ r.filter (fun v => v ≠ c ∧ (neighbors G r v).card = 1),
        rootedDelete G c k (r.erase v)

def totalDelete (G : SimpleGraph V) [DecidableRel G.Adj] (r : Finset V) : ℕ :=
  ∑ c ∈ r, rootedDelete G c (r.card - 1) r

/-- For adjacent vertices, the x-side consists of vertices accessible without y. -/
noncomputable def side (G : SimpleGraph V) (x y : V) : ℕ := by
  classical
  exact (Finset.univ.filter fun z => ∃ p : G.Walk x z, y ∉ p.support).card

/-- The parent points one edge toward the specified center. -/
def IsCenterParent (G : SimpleGraph V) (c : V) (parent : V → V) : Prop :=
  ∀ x, x ≠ c → G.Adj x (parent x) ∧
    ∀ p : G.Walk x c, p.IsPath → (p.support.drop 1).head? = some (parent x)

def rootedCount (G : SimpleGraph V) [DecidableRel G.Adj] (c : V) : ℕ :=
  rootedDelete G c (Fintype.card V - 1) Finset.univ

def messageEquations (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : V → V → ℚ) : Prop :=
  ∀ x y, G.Adj x y →
    b x y = (rootedCount G y : ℚ) +
      ∑ z ∈ (neighbors G Finset.univ y).erase x,
        ((side G y z : ℚ) / ((side G y z : ℚ) - 1)) * b y z

end JoinSupport

namespace JoinSupport
open scoped BigOperators

variable {J H T : Type*} [DecidableEq J] [Fintype J] [Fintype H]
  [DecidableEq T] [Fintype T]
variable (G : Histories J H T) (w : T → ℚ)

theorem prefix_partition (p : List J) (hp : p.length < G.depth) :
    prefixMass G w p = ∑ j : J, prefixMass G w (p ++ [j]) := by
  sorry

theorem calibrated_history (h : H) (hw : ∀ t, 0 ≤ w t)
    (hpos : 0 < w (G.terminal h)) :
    historyProbability G w [] (G.moves h) =
      rate G w (G.terminal h) / reachableWeight G w := by
  sorry

theorem calibrated_terminal (t : T) (hw : ∀ a, 0 ≤ w a)
    (hpos : 0 < reachableWeight G w) :
    (∑ h ∈ (Finset.univ.filter fun h => G.terminal h = t),
      historyProbability G w [] (G.moves h)) =
      normalize w (reach G) t := by
  sorry

theorem best_reachable_restriction (hw : ∀ t, 0 ≤ w t)
    (hpos : 0 < reachableWeight G w) :
    let p := normalize w Finset.univ
    let loss := (∑ t ∈ (Finset.univ \ reach G), w t) / (∑ t, w t)
    totalVariation p (normalize w (reach G)) = loss ∧
      ∀ q : T → ℚ, (∀ t, 0 ≤ q t) → (∑ t, q t) = 1 →
        (∀ t ∉ reach G, q t = 0) → loss ≤ totalVariation p q := by
  sorry

variable {V : Type*} [DecidableEq V] [Fintype V]
variable (A : SimpleGraph V) [DecidableRel A.Adj]

theorem rooted_hook (tree : A.IsTree) (c : V) (parent : V → V)
    (hp : IsCenterParent A c parent) :
    (rootedCount A c : ℚ) =
      ((Fintype.card V - 1).factorial : ℚ) /
        ∏ x ∈ Finset.univ.erase c, (side A x (parent x) : ℚ) := by
  sorry

theorem reroot_count (tree : A.IsTree) (x y : V) (adj : A.Adj x y) :
    (rootedCount A y : ℚ) =
      (rootedCount A x : ℚ) * (side A y x : ℚ) / (side A x y : ℚ) := by
  sorry

theorem messages_exist_and_agree (tree : A.IsTree) :
    (∃ b, messageEquations A b) ∧
      ∀ b b', messageEquations A b → messageEquations A b' →
        ∀ x y, A.Adj x y → b x y = b' x y := by
  sorry

theorem first_join_count (tree : A.IsTree) (v y : V)
    (hv : (neighbors A Finset.univ v).card = 1) (adj : A.Adj v y)
    (b : V → V → ℚ) (hb : messageEquations A b) :
    (totalDelete A (Finset.univ.erase v) : ℚ) =
      b v y / ((Fintype.card V : ℚ) - 1) := by
  sorry

end JoinSupport
