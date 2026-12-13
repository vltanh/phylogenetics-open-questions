import Mathlib

open scoped Topology

open scoped BigOperators Classical
open Filter Set MeasureTheory

noncomputable section

namespace ShortEdgeNNI

abbrev Node (n : ℕ) := Fin (2*n - 2)
abbrev Edge (n : ℕ) := Fin (2*n - 3)
abbrev Pattern (n : ℕ) := Fin n → Fin 4
abbrev Rates (n : ℕ) := Edge n → ℝ

structure Topology (n : ℕ) where
  endpoint : Edge n → Node n × Node n
  leaf : Fin n → Node n
  graph : SimpleGraph (Node n)
  isTree : graph.IsTree
  joins : ∀ u v, graph.Adj u v ↔
    ∃ e, endpoint e = (u, v) ∨ endpoint e = (v, u)
  noLoops : ∀ e, (endpoint e).1 ≠ (endpoint e).2
  edgeOnce : ∀ e f, endpoint e = endpoint f ∨ endpoint e = Prod.swap (endpoint f) → e = f
  leafInjective : Function.Injective leaf
  degrees : ∀ v,
    (Finset.univ.filter (fun e => (endpoint e).1 = v ∨ (endpoint e).2 = v)).card =
      if v ∈ Finset.univ.image leaf then 1 else 3

def jcEntry (p : ℝ) (i j : Fin 4) : ℝ := if i = j then 1 - p else p / 3

def leafProbability {n : ℕ} (T : Topology n) (rates : Rates n)
    (x : Pattern n) : ℝ :=
  (1/4 : ℝ) * ∑ z : Node n → Fin 4, if ∀ i, z (T.leaf i) = x i then
    ∏ e : Edge n, jcEntry (rates e) (z (T.endpoint e).1) (z (T.endpoint e).2) else 0

def changeEdges {n : ℕ} (T : Topology n) (z : Node n → Bool) : Finset (Edge n) :=
  Finset.univ.filter (fun e => z (T.endpoint e).1 ≠ z (T.endpoint e).2)

def extension {n : ℕ} (T : Topology n) (x : Fin n → Bool) (z : Node n → Bool) : Prop :=
  ∀ i, z (T.leaf i) = x i

def cutSize {n : ℕ} (T : Topology n) (x : Fin n → Bool) : ℕ :=
  sInf {k | ∃ z, extension T x z ∧ k = (changeEdges T z).card}

def displays {n : ℕ} (T : Topology n) (e : Edge n) (x : Fin n → Bool) : Prop :=
  (∃ i j, x i ≠ x j) ∧ ∃ z, extension T x z ∧ changeEdges T z = {e}

def cutPoly {n : ℕ} (T : Topology n) (x : Fin n → Bool) (r : Rates n) : ℝ :=
  ∑ z : Node n → Bool, if extension T x z ∧ (changeEdges T z).card = cutSize T x then
    ∏ e ∈ changeEdges T z, r e else 0

def leading {n : ℕ} (T : Topology n) (α : Rates n)
    (splits : Edge n → Fin n → Bool) : ℝ :=
  ∑ s, α s * (cutSize T (splits s) : ℝ)

def nextObjective {n : ℕ} (T : Topology n) (α : Rates n)
    (splits : Edge n → Fin n → Bool) (r : Rates n) : ℝ :=
  -(∑ e, r e) + ∑ s, α s * Real.log (cutPoly T (splits s) r)

def nextScore {n : ℕ} (T : Topology n) (α : Rates n)
    (splits : Edge n → Fin n → Bool) : ℝ :=
  sSup {v | ∃ r : Rates n, (∀ e, 0 ≤ r e) ∧
    (∑ e, r e) = leading T α splits ∧ (∀ s, 0 < cutPoly T (splits s) r) ∧
    v = nextObjective T α splits r}

def pureLaw {n : ℕ} (T : Topology n) (α : Rates n) (ε : ℝ) : Pattern n → ℝ :=
  leafProbability T (fun e => 3*(1-Real.exp (-4*ε*α e/3))/4)

def profileExpected {n : ℕ} (T : Topology n) (p : Pattern n → ℝ) : ℝ :=
  sSup {l | ∃ r : Rates n, (∀ e, r e ∈ Ioo 0 (3/4)) ∧
    l = ∑ x, p x * Real.log (leafProbability T r x)}

def pathProduct {n : ℕ} (paths : Finset (Finset (Edge n))) (r : Rates n) : ℝ :=
  ∏ P ∈ paths, ∑ e ∈ P, r e

def crossesOnce {n : ℕ} (T : Topology n) (x : Fin n → Bool)
    (paths : Finset (Finset (Edge n))) : Prop :=
  (∀ P ∈ paths, ∀ Q ∈ paths, P ≠ Q → Disjoint P Q) ∧
  paths.card = cutSize T x ∧
  ∀ z : Node n → Bool, extension T x z → (changeEdges T z).card = cutSize T x →
    ∀ P ∈ paths, (P ∩ changeEdges T z).card = 1

abbrev Leaf := Fin 5
abbrev Cherry := Finset Leaf
abbrev Core := Finset Cherry

def validCore (T : Core) : Prop :=
  T.card = 2 ∧ (∀ c ∈ T, c.card = 2) ∧
    ∀ a ∈ T, ∀ b ∈ T, a ≠ b → Disjoint a b

abbrev Five := {T : Core // validCore T}

def referenceCore : Core := {{0,1},{2,3}}
def coreMatches (T : Core) : ℕ := (T ∩ referenceCore).card
def coreNNI (T U : Core) : Prop := T ≠ U ∧ (T ∩ U).Nonempty

def crossed (T : Core) : Prop :=
  ∀ c ∈ T, (c ∩ ({0,1} : Cherry)).Nonempty ∧ (c ∩ ({2,3} : Cherry)).Nonempty

def realizes (T : Five) (R : Topology 5) : Prop :=
  ∀ c : Cherry, c.card = 2 →
    (c ∈ T.val ↔ ∃ e, displays R e (fun i => decide (i ∈ c)))

def edgeCoefficient (α : Rates 5) (splits : Edge 5 → Leaf → Bool) (c : Cherry) : ℝ :=
  ∑ s, if (∀ i, splits s i = decide (i ∈ c)) ∨
    (∀ i, splits s i = !(decide (i ∈ c))) then α s else 0

def strictFive (α : Rates 5) (splits : Edge 5 → Leaf → Bool) : Prop :=
  ∃ A ∈ referenceCore, ∃ B ∈ referenceCore, A ≠ B ∧ ∃ a ∈ A,
    edgeCoefficient α splits B *
        (edgeCoefficient α splits {a} + edgeCoefficient α splits A) >
      ∏ b ∈ B, (edgeCoefficient α splits {b} + edgeCoefficient α splits B)

def improves (rep : Five → Topology 5) (α : Rates 5)
    (splits : Edge 5 → Leaf → Bool) (T U : Five) : Prop :=
  coreNNI T.val U.val ∧
    (leading (rep U) α splits < leading (rep T) α splits ∨
      (leading (rep U) α splits = leading (rep T) α splits ∧
        nextScore (rep T) α splits < nextScore (rep U) α splits))

def jTerm (x : ℝ) : ℝ := x * Real.log x - x

def h (w : ℝ) : ℝ := -w * Real.log w - (1-w) * Real.log (1-w)

def profile (a b c d w : ℝ) : ℝ :=
  b*h w + jTerm (a+b*w) + jTerm (c+b*(1-w)) +
    jTerm (d+b*(1-w)) + jTerm (b*w)

def quad (a b c d z : ℝ) : ℝ :=
  -2*b^2*z^2 + b*(a+b-c-d)*z - c*d

def priorsRegular (ρ : Five → Measure (Rates 5)) : Prop :=
  ∀ T, IsProbabilityMeasure (ρ T) ∧
    ∀ U : Set (Rates 5), IsOpen U →
      (∃ r ∈ U, ∀ e, r e ∈ Ioo 0 (3/4)) → 0 < ρ T U

def posterior {N : ℕ} (rep : Five → Topology 5) (ρ : Five → Measure (Rates 5))
    (prior : Five → ℝ) (data : Fin N → Pattern 5) : Five → ℝ :=
  let mass := fun T => prior T *
    ∫ r in {r : Rates 5 | ∀ e, r e ∈ Icc 0 (3/4)},
      ∏ i, leafProbability (rep T) r (data i) ∂ρ T
  fun T => mass T / ∑ U, mass U

def heatBath (post : Five → ℝ) (T U : Five) : ℝ :=
  (1/2 : ℝ) * ∑ c ∈ T.val,
    if c ∈ U.val then post U / ∑ V : Five, if c ∈ V.val then post V else 0 else 0

def run (post : Five → ℝ) (T : Five) : ℕ → Five → ℝ
  | 0 => fun U => if T = U then 1 else 0
  | m+1 => fun U => ∑ V, run post T m V * heatBath post V U

def tv {Ω : Type} [Fintype Ω] (p q : Ω → ℝ) : ℝ :=
  (∑ x, |p x - q x|) / 2

def sampleProbability {N : ℕ} (p : Pattern 5 → ℝ) (event : (Fin N → Pattern 5) → Prop) : ℝ :=
  ∑ data : Fin N → Pattern 5, if event data then ∏ i, p (data i) else 0

end ShortEdgeNNI
