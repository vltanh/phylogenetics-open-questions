module

public import Mathlib

@[expose] public section

open scoped BigOperators

noncomputable section

namespace NNISPRGap

abbrev Leaf := Fin 5
abbrev Cherry := Finset Leaf
abbrev Core := Finset Cherry

def validCore (T : Core) : Prop :=
  T.card = 2 ∧ (∀ c ∈ T, c.card = 2) ∧
    ∀ a ∈ T, ∀ b ∈ T, a ≠ b → Disjoint a b

def trap : Core := {{0, 4}, {1, 2}}
def mode : Core := {{0, 3}, {1, 4}}
def bridge : Core := {{0, 2}, {1, 4}}

def cherryWeight (c : Cherry) : ℕ :=
  if c = {1, 2} then 1 else if c = {0, 4} then 2 else
    if c = {1, 4} then 3 else if c = {0, 3} then 1 else 0

def coreScore (T : Core) : ℕ := 14 - ∑ c ∈ T, cherryWeight c

def coreNNI (T U : Core) : Prop := T ≠ U ∧ (T ∩ U).Nonempty

def quartetSplit (T : Core) (i : Leaf) : Finset (Finset Cherry) :=
  (T.filter fun c => i ∉ c).image
    fun c => {c, (Finset.univ.erase i) \ c}

def leafSPR (T U : Core) : Prop :=
  T ≠ U ∧ ∃ i : Leaf, quartetSplit T i = quartetSplit U i

def weightedScore {T S : Type} [Fintype S]
    (weight : S → ℕ) (cut : T → S → ℕ) (x : T) : ℕ :=
  ∑ s, weight s * cut x s

abbrev Node (n : ℕ) := Fin (2*n - 2)
abbrev Edge (n : ℕ) := Fin (2*n - 3)
abbrev Pattern (n : ℕ) := Fin n → Fin 4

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

def jcEntry (t : ℝ) (i j : Fin 4) : ℝ :=
  if i = j then (1 + 3 * Real.exp (-4*t/3)) / 4 else
    (1 - Real.exp (-4*t/3)) / 4

def leafProbability {n : ℕ} (T : Topology n) (length : Edge n → ℝ)
    (x : Pattern n) : ℝ := by
  classical
  exact (1 / 4 : ℝ) * ∑ z : Node n → Fin 4, if ∀ i, z (T.leaf i) = x i then
    ∏ e : Edge n, jcEntry (length e) (z (T.endpoint e).1) (z (T.endpoint e).2) else 0

def cutSize {n : ℕ} (T : Topology n) (x : Fin n → Bool) : ℕ :=
  sInf {k | ∃ z : Node n → Bool,
    (∀ i, z (T.leaf i) = x i) ∧ k =
      (Finset.univ.filter (fun e => z (T.endpoint e).1 ≠ z (T.endpoint e).2)).card}

def displaysEdge {n : ℕ} (T : Topology n) (e : Edge n) (x : Fin n → Bool) : Prop :=
  (∃ i j, x i ≠ x j) ∧ ∃ z : Node n → Bool,
    (∀ i, z (T.leaf i) = x i) ∧
      ∀ f : Edge n, (z (T.endpoint f).1 ≠ z (T.endpoint f).2 ↔ f = e)

def mixtureLaw {n k : ℕ} (T : Fin k → Topology n)
    (a : Fin k → Edge n → ℝ) (p : Fin k → ℝ)
    (s : ℝ) (x : Pattern n) : ℝ :=
  ∑ j, p j * leafProbability (T j) (fun e => s * a j e) x

def leadingScore {n k : ℕ} (T : Topology n) (a : Fin k → Edge n → ℝ)
    (p : Fin k → ℝ) (split : Fin k → Edge n → Fin n → Bool) : ℝ :=
  ∑ j, p j * ∑ e, a j e * (cutSize T (split j e) : ℝ)

def profileExpected {n : ℕ} (T : Topology n) (p : Pattern n → ℝ) : ℝ :=
  sSup {l | ∃ t : Edge n → ℝ, (∀ e, 0 ≤ t e) ∧
    (∀ x, 0 < leafProbability T t x) ∧
    l = ∑ x, p x * Real.log (leafProbability T t x)}

def jcMixtureExpansionStatement {n k : ℕ} (_hn : 3 ≤ n)
    (T : Fin k → Topology n) (S : Topology n)
    (a : Fin k → Edge n → ℝ) (_ha : ∀ i e, 0 < a i e)
    (w : Fin k → ℝ) (_hw : ∀ j, 0 < w j) (_hsum : ∑ j, w j = 1)
    (split : Fin k → Edge n → Fin n → Bool)
    (_he : ∀ j e, displaysEdge (T j) e (split j e)) : Prop :=
    ∃ C s₀ : ℝ, 0 < C ∧ 0 < s₀ ∧ ∀ s ∈ Set.Ioo (0 : ℝ) s₀,
      |profileExpected S (mixtureLaw T a w s) -
        (-Real.log 4 + leadingScore S a w split * s * Real.log s)| ≤
        C * s * Real.log (Real.log (1 / s))

abbrev Distribution (Ω : Type) := Ω → ℝ
abbrev Kernel (Ω : Type) := Ω → Ω → ℝ

def pmf {Ω : Type} [Fintype Ω] (w : Distribution Ω) : Prop :=
  (∀ x, 0 ≤ w x) ∧ ∑ x, w x = 1

def stochastic {Ω : Type} [Fintype Ω] (P : Kernel Ω) : Prop :=
  ∀ x, pmf (P x)

def stationary {Ω : Type} [Fintype Ω] (P : Kernel Ω) (π : Distribution Ω) : Prop :=
  ∀ y, ∑ x, π x * P x y = π y

def tv {Ω : Type} [Fintype Ω] (p q : Distribution Ω) : ℝ :=
  (∑ x, |p x - q x|) / 2

def advance {Ω : Type} [Fintype Ω] (P : Kernel Ω) (p : Distribution Ω) :
    Distribution Ω :=
  fun y => ∑ x, p x * P x y

def run {Ω : Type} [Fintype Ω] [DecidableEq Ω] (P : Kernel Ω) (x : Ω) :
    ℕ → Distribution Ω
  | 0 => fun y => if x = y then 1 else 0
  | t + 1 => advance P (run P x t)

def survive {Ω : Type} [Fintype Ω] [DecidableEq Ω] (P : Kernel Ω) (goal x : Ω) :
    ℕ → ℝ
  | 0 => if x = goal then 0 else 1
  | t+1 => if x = goal then 0 else ∑ y, P x y * survive P goal y t

def blockMass {Ω : Type} (w : Distribution Ω) (B : Finset Ω) (z : Ω) : ℝ := by
  classical
  exact if z ∈ B then w z / ∑ v ∈ B, w v else 0

def probabilitySet {Ω : Type} [Fintype Ω] (p : Distribution Ω)
    (A : Ω → Prop) : ℝ := by
  classical
  exact ∑ x, if A x then p x else 0

end NNISPRGap
