import Mathlib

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

/-- Each edge records whether its endpoints differ. -/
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

structure PriorHist where
  negTwo : ℝ
  negOne : ℝ
  zero : ℝ
  posOne : ℝ
  posTwo : ℝ

def PriorHist.negative (H : PriorHist) : ℝ := H.negTwo + H.negOne
def PriorHist.positive (H : PriorHist) : ℝ := H.posOne + H.posTwo

/-- The signs of the child cost gaps determine the gap at the parent. -/
def priorCombine (t : ℝ) (L R : PriorHist) : PriorHist where
  negTwo := L.negative * R.negative
  negOne := L.negative * R.zero + L.zero * R.negative
  zero := L.zero * R.zero +
    t * (L.positive * R.negative + L.negative * R.positive)
  posOne := L.positive * R.zero + L.zero * R.positive
  posTwo := L.positive * R.positive

/-- Leaf entries encode signs. Root cost differences at forks lie in [-2,2]. -/
def priorHist (t : ℝ) : Tree → PriorHist
  | .leaf => ⟨0, 1, 0, 1, 0⟩
  | .fork l r => priorCombine t (priorHist t l) (priorHist t r)

/-- q^(number of edges) times the weighted one-history MAP mass. -/
def priorHistogramAccuracy (p alpha : ℝ) (T : Tree) : ℝ :=
  if T = .leaf then 1 else
    let t := p / (1 - p)
    let H := priorHist t T
    (1 - p) ^ edgeCount T *
      (H.negTwo * max (alpha * t ^ 2) (1 - alpha) +
       H.negOne * max (alpha * t) (1 - alpha) +
       H.zero * max alpha (1 - alpha) +
       H.posOne * max alpha ((1 - alpha) * t) +
       H.posTwo * max alpha ((1 - alpha) * t ^ 2))

def priorMass (p a : ℝ) (T : Tree) (o : Obs T) (h : Ext T) : ℝ :=
  rawMass p T o h * (if rootState T o h then 1-a else a)

def priorTable (t a : ℝ) (s u : RootSet) : ℝ :=
  max (t ^ (outside s false + outside u false) * a)
      (t ^ (outside s true + outside u true) * (1-a))

def priorBest (p a : ℝ) : (T : Tree) → Obs T → ℝ
  | .leaf, o => if rootState .leaf o PUnit.unit then 1-a else a
  | .fork l r, o =>
    let t := p/(1-p)
    (1-p)^edgeCount (.fork l r) * (t^fitchScore l o.1 * t^fitchScore r o.2 *
      priorTable t a (fitchSet l o.1) (fitchSet r o.2))

def withParent (T : Tree) (o : Obs T) (b : Bool) : ℕ :=
  fitchScore T o + outside (fitchSet T o) b

def pairGain (a u : ℝ) := max 1 (max a (1-a) * (1+u))

inductive Envelope (r : ℝ) : ℕ → ℝ → ℝ → Prop
  | value {x : ℝ} (hx : 0 ≤ x) : Envelope r 0 x x
  | relax {n m : ℕ} {x y : ℝ} (h : Envelope r n x y) (hn : n ≤ m) : Envelope r m x y
  | add {n : ℕ} {x y z w : ℝ} (h : Envelope r n x y) (g : Envelope r n z w) :
      Envelope r n (x+z) (y+w)
  | best {n : ℕ} {x y z w : ℝ} (h : Envelope r n x y) (g : Envelope r n z w) :
      Envelope r n (max x z) (max y w)
  | times {n m : ℕ} {x y z w : ℝ} (h : Envelope r n x y) (g : Envelope r m z w) :
      Envelope r (n+m) (x*z) (y*w)
  | roundDown {n : ℕ} {x y z : ℝ} (h : Envelope r n x y) (lo : r*y ≤ z) (hi : z ≤ y) :
      Envelope r (n+1) x z

end
end CompleteHistory
-- END SHARED DEFINITIONS

namespace CompleteHistoryChallenge

open CompleteHistory Filter
open scoped BigOperators Topology

theorem fitch_lower (T : Tree) (o : Obs T) (h : Ext T) :
    fitchScore T o + outside (fitchSet T o) (rootState T o h) ≤ changes T o h := by
  sorry

theorem fitch_attains (T : Tree) (o : Obs T) (b : Bool) (hb : permits (fitchSet T o) b) :
    ∃ h : Ext T, rootState T o h = b ∧ changes T o h = fitchScore T o := by
  sorry

theorem fitch_optimal (T : Tree) (o : Obs T) :
    (∀ h : Ext T, fitchScore T o ≤ changes T o h) ∧
    ∃ h : Ext T, changes T o h = fitchScore T o := by
  sorry

theorem pointwise_map (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (T : Tree) (o : Obs T) :
    (∀ h : Ext T, jointMass p T o h ≤ scoreMass p T o) ∧
    ∃ h : Ext T, jointMass p T o h = scoreMass p T o := by
  sorry

theorem histogram_fold (t : ℝ) (T : Tree) :
    histogram t T .zero = (pairFold t T).1 ∧
    histogram t T .one = (pairFold t T).1 ∧
    histogram t T .both = (pairFold t T).2 := by
  sorry

theorem combine_assoc (t : ℝ) (x y z : ℝ × ℝ) :
    combine t (combine t x y) z = combine t x (combine t y z) := by
  sorry

theorem fold_shape_independent (t : ℝ) (T : Tree) :
    pairFold t T = pairPower t (leaves T) := by
  sorry

theorem score_sum (t : ℝ) (T : Tree) :
    (∑ o : Obs T, t ^ fitchScore T o) = scorePolynomial t (leaves T) := by
  sorry

theorem scorePolynomial_recurrence (t : ℝ) (n : ℕ) :
    scorePolynomial t (n + 2) = scorePolynomial t (n + 1) + 2 * t * scorePolynomial t n := by
  sorry

theorem accuracy_score_formula (p : ℝ) (hp : 1 - p ≠ 0) (k : ℕ) :
    accuracy p k = (1 - p) ^ (2 * k) / 2 * scorePolynomial (p / (1 - p)) (k + 1) := by
  sorry

theorem complete_history_optimal (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (T : Tree) :
    (∀ decoder : (o : Obs T) → Ext T,
      success p T decoder ≤ accuracy p (leaves T - 1)) ∧
    ∃ decoder : (o : Obs T) → Ext T,
      success p T decoder = accuracy p (leaves T - 1) := by
  sorry

theorem randomized_history_bound (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (T : Tree) (weights : (o : Obs T) → Ext T → ℝ)
    (hnonneg : ∀ o h, 0 ≤ weights o h) (hnormal : ∀ o, ∑ h, weights o h = 1) :
    randomizedSuccess p T weights ≤ accuracy p (leaves T - 1) := by
  sorry

theorem topology_independent (p : ℝ) (hp : 1 - p ≠ 0) (T U : Tree)
    (hn : leaves T = leaves U) : bayesValue p T = bayesValue p U := by
  sorry

theorem edgeRecord_injective (T : Tree) (o : Obs T) : Function.Injective (edgeRecord T o) := by
  sorry

theorem complete_edges_optimal (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (T : Tree) :
    (∀ decoder : Obs T → EdgeRecord T,
      edgeSuccess p T decoder ≤ accuracy p (leaves T - 1)) ∧
    ∃ decoder : Obs T → EdgeRecord T,
      edgeSuccess p T decoder = accuracy p (leaves T - 1) := by
  sorry

theorem randomized_edges_bound (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (T : Tree) (weights : Obs T → EdgeRecord T → ℝ)
    (hnonneg : ∀ o record, 0 ≤ weights o record)
    (hnormal : ∀ o, ∑ record, weights o record = 1) :
    randomizedEdgeSuccess p T weights ≤ accuracy p (leaves T - 1) := by
  sorry

theorem accuracy_closed_form (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1 / 2) (k : ℕ) :
    accuracy p k =
      ((1 - p) - (coeffA p - root p)) / (2 * root p - coeffA p) * root p ^ k +
      (root p - (1 - p)) / (2 * root p - coeffA p) * (coeffA p - root p) ^ k := by
  sorry

theorem root_characteristic (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    root p ^ 2 = coeffA p * root p + coeffB p := by
  sorry

theorem root_bounds (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    1 - p ≤ root p ∧ root p ≤ 1 := by
  sorry

theorem root_positive (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    0 < root p := by
  sorry

theorem root_gap_identity (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    (1 - root p) * (1 + root p - coeffA p) =
      p ^ 2 * (5 - 6 * p + 2 * p ^ 2) := by
  sorry

theorem root_lt_one (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1 / 2) :
    root p < 1 := by
  sorry

theorem root_global_gap (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    (5 / 4) * p ^ 2 ≤ 1 - root p ∧ 1 - root p ≤ 5 * p ^ 2 := by
  sorry

theorem accuracy_bounds (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1 / 2) (k : ℕ) :
    (1 - p) * root p ^ k ≤ accuracy p k ∧ accuracy p k ≤ root p ^ k := by
  sorry

theorem accuracy_positive (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1 / 2) (k : ℕ) :
    0 < accuracy p k := by
  sorry

theorem root_quadratic_bounds (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1 / 10) :
    1 - 5 * p ^ 2 ≤ root p ∧ root p ≤ 1 - 5 * p ^ 2 + 16 * p ^ 3 := by
  sorry

theorem root_log_error (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1 / 10) :
    |Real.log (root p) + 5 * p ^ 2| ≤ 20 * p ^ 3 := by
  sorry

theorem accuracy_log_bounds (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1 / 2) (k : ℕ) :
    Real.log (1 - p) + (k : ℝ) * Real.log (root p) ≤ Real.log (accuracy p k) ∧
      Real.log (accuracy p k) ≤ (k : ℝ) * Real.log (root p) := by
  sorry

theorem accuracy_global_log_upper (p : ℝ) (hp : 0 ≤ p)
    (hp1 : p ≤ 1 / 2) (k : ℕ) :
    Real.log (accuracy p k) ≤ -(5 / 4) * (k : ℝ) * p ^ 2 := by
  sorry

theorem accuracy_global_upper (p : ℝ) (hp : 0 ≤ p)
    (hp1 : p ≤ 1 / 2) (k : ℕ) :
    accuracy p k ≤ Real.exp (-(5 / 4) * (k : ℝ) * p ^ 2) := by
  sorry

theorem accuracy_log_error (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1 / 10) (k : ℕ) :
    |Real.log (accuracy p k) + 5 * ((k : ℝ) + 1) * p ^ 2| ≤
      20 * ((k : ℝ) + 1) * p ^ 3 + 3 * p := by
  sorry

theorem accuracy_log_critical_window {ι : Type*} {l : Filter ι}
    (p : ι → ℝ) (k : ι → ℕ) (lam : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp0 : Tendsto p l (𝓝 0))
    (hscale : Tendsto (fun i => ((k i : ℝ) + 1) * (p i) ^ 2) l (𝓝 lam)) :
    Tendsto (fun i => Real.log (accuracy (p i) (k i))) l (𝓝 (-5 * lam)) := by
  sorry

theorem accuracy_critical_window {ι : Type*} {l : Filter ι}
    (p : ι → ℝ) (k : ι → ℕ) (lam : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp0 : Tendsto p l (𝓝 0))
    (hscale : Tendsto (fun i => ((k i : ℝ) + 1) * (p i) ^ 2) l (𝓝 lam)) :
    Tendsto (fun i => accuracy (p i) (k i)) l (𝓝 (Real.exp (-5 * lam))) := by
  sorry

theorem flip_tends_zero_of_scale {ι : Type*} {l : Filter ι}
    (p : ι → ℝ) (k : ι → ℕ) (hp : ∀ i, 0 ≤ p i)
    (hscale : Tendsto (fun i => ((k i : ℝ) + 1) * (p i) ^ 2) l (𝓝 0)) :
    Tendsto p l (𝓝 0) := by
  sorry

theorem accuracy_consistency_iff (p : ℕ → ℝ)
    (hp : ∀ n, 0 ≤ p n) (hpHalf : ∀ n, p n ≤ 1 / 2) :
    Tendsto (fun n => accuracy (p n) n) atTop (𝓝 1) ↔
      Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (p n) ^ 2) atTop (𝓝 0) := by
  sorry

theorem accuracy_tends_zero_of_scale_top (p : ℕ → ℝ)
    (hp : ∀ n, 0 ≤ p n) (hpHalf : ∀ n, p n ≤ 1 / 2)
    (hscale : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (p n) ^ 2) atTop atTop) :
    Tendsto (fun n => accuracy (p n) n) atTop (𝓝 0) := by
  sorry

theorem accuracy_global_log_lower (p : ℝ) (hp : 0 ≤ p)
    (hpHalf : p ≤ 1 / 2) (k : ℕ) :
    -2 * p - 10 * (k : ℝ) * p ^ 2 ≤ Real.log (accuracy p k) := by
  sorry

theorem accuracy_vanishing_iff (p : ℕ → ℝ)
    (hp : ∀ n, 0 ≤ p n) (hpHalf : ∀ n, p n ≤ 1 / 2) :
    Tendsto (fun n => accuracy (p n) n) atTop (𝓝 0) ↔
      Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (p n) ^ 2) atTop atTop := by
  sorry

theorem flip_tends_zero_of_finite_scale (p : ℕ → ℝ) (lam : ℝ)
    (hp : ∀ n, 0 ≤ p n)
    (hscale : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (p n) ^ 2) atTop (𝓝 lam)) :
    Tendsto p atTop (𝓝 0) := by
  sorry

theorem accuracy_sequence_window (p : ℕ → ℝ) (lam : ℝ)
    (hp : ∀ n, 0 ≤ p n)
    (hscale : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (p n) ^ 2) atTop (𝓝 lam)) :
    Tendsto (fun n => accuracy (p n) n) atTop (𝓝 (Real.exp (-5 * lam))) := by
  sorry

theorem tree_critical_window (p : ℕ → ℝ) (lam : ℝ)
    (hp : ∀ n, 0 ≤ p n) (hpHalf : ∀ n, p n ≤ 1 / 2)
    (T : ℕ → Tree) (hn : ∀ n, leaves (T n) = n + 1)
    (hscale : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (p n) ^ 2) atTop (𝓝 lam)) :
    Tendsto (fun n => bayesValue (p n) (T n)) atTop (𝓝 (Real.exp (-5 * lam))) := by
  sorry

theorem tree_consistency_iff (p : ℕ → ℝ)
    (hp : ∀ n, 0 ≤ p n) (hpHalf : ∀ n, p n ≤ 1 / 2)
    (T : ℕ → Tree) (hn : ∀ n, leaves (T n) = n + 1) :
    Tendsto (fun n => bayesValue (p n) (T n)) atTop (𝓝 1) ↔
      Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (p n) ^ 2) atTop (𝓝 0) := by
  sorry

theorem tree_vanishing_iff (p : ℕ → ℝ)
    (hp : ∀ n, 0 ≤ p n) (hpHalf : ∀ n, p n ≤ 1 / 2)
    (T : ℕ → Tree) (hn : ∀ n, leaves (T n) = n + 1) :
    Tendsto (fun n => bayesValue (p n) (T n)) atTop (𝓝 0) ↔
      Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (p n) ^ 2) atTop atTop := by
  sorry

theorem priorCombine_sym (t : ℝ) (L R : PriorHist)
    (hL : L.negTwo = L.posTwo ∧ L.negOne = L.posOne)
    (hR : R.negTwo = R.posTwo ∧ R.negOne = R.posOne) :
    (priorCombine t L R).negTwo = (priorCombine t L R).posTwo ∧
    (priorCombine t L R).negOne = (priorCombine t L R).posOne := by
  sorry

theorem priorHist_sym (t : ℝ) (T : Tree) :
    (priorHist t T).negTwo = (priorHist t T).posTwo ∧
    (priorHist t T).negOne = (priorHist t T).posOne := by
  sorry

theorem priorHist_nonnegative (t : ℝ) (ht : 0 ≤ t) (T : Tree) :
    0 ≤ (priorHist t T).negTwo ∧
    0 ≤ (priorHist t T).negOne ∧
    0 ≤ (priorHist t T).zero ∧
    0 ≤ (priorHist t T).posOne ∧
    0 ≤ (priorHist t T).posTwo := by
  sorry

theorem priorHist_tie_bound (t : ℝ) (ht : 0 ≤ t) (T : Tree) :
    (priorHist t T).zero ≤ 2 * t * (priorHist t T).positive := by
  sorry

theorem parent_optimum (T : Tree) (o : Obs T) (b : Bool) :
    (∀ h : Ext T, withParent T o b ≤ changes T o h + different b (rootState T o h)) ∧
    ∃ h : Ext T, withParent T o b = changes T o h + different b (rootState T o h) := by
  sorry

theorem prior_pointwise (p a : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1/2)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (T : Tree) (o : Obs T) :
    (∀ h : Ext T, priorMass p a T o h ≤ priorBest p a T o) ∧
    ∃ h : Ext T, priorMass p a T o h = priorBest p a T o := by
  sorry

theorem prior_pair (t : ℝ) (T : Tree) :
    (priorHist t T).positive = (pairPower t (leaves T)).1 ∧
    (priorHist t T).zero = (pairPower t (leaves T)).2 := by
  sorry

theorem prior_negative (t : ℝ) (T : Tree) :
    (priorHist t T).negative = (priorHist t T).positive := by
  sorry

theorem prior_sum (p a : ℝ) (ht : 0 ≤ p/(1-p)) (T : Tree) :
    (∑ o, priorBest p a T o) = priorHistogramAccuracy p a T := by
  sorry

theorem prior_optimal (p a : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1/2)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (T : Tree) :
    (∀ d : Obs T → Ext T, (∑ o, priorMass p a T o (d o)) ≤ priorHistogramAccuracy p a T) ∧
    ∃ d : Obs T → Ext T, (∑ o, priorMass p a T o (d o)) = priorHistogramAccuracy p a T := by
  sorry

theorem gain_identity (a u : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (_hu : 0 ≤ u) (hu' : u ≤ 1) :
    max (a*u) (1-a) + max a ((1-a)*u) = pairGain a u := by
  sorry

theorem prior_expansion (p a : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1/2)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (T : Tree) (hT : T ≠ .leaf) :
    let t := p/(1-p)
    let H := priorHist t T
    priorHistogramAccuracy p a T = (1-p)^edgeCount T *
      (H.posOne * pairGain a t + H.posTwo * pairGain a (t^2) + H.zero * max a (1-a)) := by
  sorry

theorem split_formula (p a : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1/2)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (l r : Tree) :
    let t := p/(1-p)
    let v := pairPower t (leaves l + leaves r)
    let w := (pairPower t (leaves l)).1 * (pairPower t (leaves r)).1
    priorHistogramAccuracy p a (.fork l r) = (1-p)^(2*(leaves l+leaves r-1)) *
      (v.1 * pairGain a t + v.2 * max a (1-a) - w * (pairGain a t - pairGain a (t^2))) := by
  sorry

theorem gain_strict (a t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    pairGain a (t^2) < pairGain a t ↔ 0 < t ∧ t < 1 ∧ 1 < max a (1-a) * (1+t) := by
  sorry

theorem size_bounds (t : ℝ) (ht : 0 ≤ t) (m n : ℕ) :
    (pairPower t (m+n+2)).1 ≤ (pairPower t (m+2)).1 * (pairPower t (n+2)).1 ∧
    (pairPower t (m+1)).1 * (pairPower t (n+1)).1 ≤ (pairPower t (m+n+1)).1 := by
  sorry

theorem size_separation (t : ℝ) (ht : 0 < t) (m : ℕ) :
    (pairPower t (m+2)).1 < (pairPower t (m+3)).1 := by
  sorry

theorem prior_bounds (p a : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1/2)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (T : Tree) :
    accuracy p (leaves T - 1) ≤ priorHistogramAccuracy p a T ∧
    priorHistogramAccuracy p a T ≤ (1+2*(p/(1-p))) * accuracy p (leaves T - 1) := by
  sorry

theorem prior_error (p a : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1/2)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (T : Tree) (k : ℕ) (hn : leaves T = k + 1) :
    0 ≤ priorHistogramAccuracy p a T - accuracy p k ∧
    priorHistogramAccuracy p a T - accuracy p k ≤ 4 * Real.sqrt (1 / ((k:ℝ)+1)) := by
  sorry

theorem prior_limits (p a : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1/2)
    (ha : ∀ i, 0 ≤ a i) (ha' : ∀ i, a i ≤ 1) (T : ℕ → Tree)
    (hn : ∀ i, leaves (T i) = i + 1) (c : ℝ) :
    Tendsto (fun i => priorHistogramAccuracy (p i) (a i) (T i)) atTop (𝓝 c) ↔
    Tendsto (fun i => accuracy (p i) i) atTop (𝓝 c) := by
  sorry

theorem rounding_bounds (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) (n : ℕ) (x y : ℝ)
    (h : Envelope r n x y) : 0 ≤ x ∧ r^n*x ≤ y ∧ y ≤ x := by
  sorry

theorem relative_error (e : ℝ) (he : 0 ≤ e) (he' : e ≤ 1) (n : ℕ)
    (hn : 0 < n) (x y : ℝ) (h : Envelope (1-e/n) n x y) :
    (1-e)*x ≤ y ∧ y ≤ x := by
  sorry

end CompleteHistoryChallenge
