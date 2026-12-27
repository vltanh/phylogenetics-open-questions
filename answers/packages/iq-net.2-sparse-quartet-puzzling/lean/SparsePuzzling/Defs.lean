import Mathlib

open scoped BigOperators

namespace SparsePuzzling

abbrev Edge (V : Type) := Finset V

noncomputable def degree {V : Type} [Fintype V] (g : SimpleGraph V) (v : V) : ℕ := by
  classical
  exact (Finset.univ.filter (g.Adj v)).card

def Binary {V : Type} [Fintype V] (g : SimpleGraph V) : Prop :=
  g.IsTree ∧ ∀ v, degree g v = 1 ∨ degree g v = 3

noncomputable def treeEdges {V : Type} [Fintype V] [DecidableEq V] (g : SimpleGraph V) :
    Finset (Edge V) := by
  classical
  exact ((Finset.univ : Finset (V × V)).filter (fun p => g.Adj p.1 p.2)).image
    (fun p => ({p.1, p.2} : Edge V))

def edgeConnected {V : Type} [DecidableEq V] (candidates : Finset (Edge V)) : Prop :=
  ∀ e ∈ candidates, ∀ f ∈ candidates,
    Relation.ReflTransGen (fun a b : Edge V =>
      a ∈ candidates ∧ b ∈ candidates ∧ (a ∩ b).Nonempty) e f

def away {V : Type} (g : SimpleGraph V) (pivot : V) (a b : V) : Prop :=
  a ≠ pivot ∧ b ≠ pivot ∧ g.Adj a b

noncomputable def arm {V : Type} [DecidableEq V] (g : SimpleGraph V)
    (candidates : Finset (Edge V)) (pivot next : V) : Finset (Edge V) := by
  classical
  exact candidates.filter (fun e => e = {pivot, next} ∨
    ∃ v ∈ e, Relation.ReflTransGen (away g pivot) next v)

def representative {V : Type} [Fintype V] (g : SimpleGraph V) (pivot next v : V) : Prop :=
  degree g v = 1 ∧ Relation.ReflTransGen (away g pivot) next v

abbrev Extended (V : Type) := V ⊕ Bool

def attachedAdj {V : Type} [DecidableEq V] (g : SimpleGraph V) (e : Edge V) :
    Extended V → Extended V → Prop
  | .inl a, .inl b => g.Adj a b ∧ e ≠ {a, b}
  | .inl a, .inr middle => middle = true ∧ a ∈ e
  | .inr middle, .inl a => middle = true ∧ a ∈ e
  | .inr a, .inr b => a ≠ b

def consecutive {V : Type} (R : V → V → Prop) : List V → Prop
  | [] => True
  | [_] => True
  | a :: b :: tail => R a b ∧ consecutive R (b :: tail)

def pathBetween {V : Type} (R : V → V → Prop) (a b : V) (path : List V) : Prop :=
  path.head? = some a ∧ path.getLast? = some b ∧ path.Nodup ∧ consecutive R path

def displayed {V : Type} (R : V → V → Prop) (a b c d : V) : Prop :=
  ∃ left right : List V, pathBetween R a b left ∧ pathBetween R c d right ∧ List.Disjoint left right

def ceilLogTwo (count : ℕ) : ℕ := if count ≤ 1 then 0 else Nat.log2 (count - 1) + 1

def queryBound (taxa : ℕ) : ℕ := ∑ k ∈ Finset.Ico 3 taxa, ceilLogTwo (2 * k - 3)

def run {S Q R : Type} (query : S → Q) (next : S → R → S) (oracle : Q → R) (start : S) :
    ℕ → S
  | 0 => start
  | n + 1 => let latest := run query next oracle start n; next latest (oracle (query latest))

noncomputable def productProbability {A : Type} [Fintype A] {m : ℕ}
    (marginal : Fin m → A → ℝ) (event : (Fin m → A) → Prop) : ℝ := by
  classical
  exact ∑ sample : Fin m → A, if event sample then ∏ l, marginal l (sample l) else 0

noncomputable def difference (trueSplit opponent vote : Fin 3) : ℝ :=
  (if vote = trueSplit then 1 else 0) - (if vote = opponent then 1 else 0)

noncomputable def voteMargin {A : Type} [Fintype A] (mass : A → ℝ)
    (vote : A → Fin 3) (trueSplit opponent : Fin 3) : ℝ :=
  ∑ a, mass a * difference trueSplit opponent (vote a)

end SparsePuzzling
