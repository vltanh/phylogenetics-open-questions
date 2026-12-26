import Mathlib

open scoped BigOperators

set_option autoImplicit false

namespace OneSplit

abbrev Vertex (n : ℕ) := Sum (Fin n) (Fin (n - 2))
abbrev Edge (n : ℕ) := Fin (2 * n - 3)

structure Tree (n : ℕ) where
  root : Vertex n
  parent : Edge n → Vertex n
  child : Edge n → Vertex n

def Arrow {n : ℕ} (T : Tree n) (a b : Vertex n) : Prop :=
  ∃ e, T.parent e = a ∧ T.child e = b

def Below {n : ℕ} (T : Tree n) (a b : Vertex n) : Prop :=
  a = b ∨ Relation.TransGen (Arrow T) a b

/-- Orient at the unique internal neighbor of leaf zero. -/
def Binary {n : ℕ} (T : Tree n) : Prop := by
  classical
  exact
    (∃ j : Fin (n - 2), T.root = Sum.inr j) ∧
    (∃ a : Fin n, a.val = 0 ∧ Arrow T T.root (Sum.inl a)) ∧
    Function.Injective T.child ∧ (∀ e, T.child e ≠ T.root) ∧
    (∀ v, Below T T.root v) ∧
    (∀ v, (Finset.univ.filter fun e => T.parent e = v).card =
      match v with
      | Sum.inl _ => 0
      | Sum.inr _ => if v = T.root then 3 else 2)

def LeafSide {n : ℕ} (T : Tree n) (e : Edge n) (A : Finset (Fin n)) : Prop :=
  ∀ a, a ∈ A ↔ Below T (T.child e) (Sum.inl a)

def Displays {n : ℕ} (T : Tree n) (A : Finset (Fin n)) : Prop :=
  ∃ e, LeafSide T e A ∨ LeafSide T e Aᶜ

def SharesSplit {n r : ℕ} (Ts : Fin r → Tree n) : Prop :=
  ∃ A : Finset (Fin n), 2 ≤ A.card ∧ A.card + 2 ≤ n ∧ ∀ i, Displays (Ts i) A

structure TreeIso {n : ℕ} (T T' : Tree n) where
  vertex : Vertex n ≃ Vertex n
  edge : Edge n ≃ Edge n
  fixLeaf : ∀ i, vertex (Sum.inl i) = Sum.inl i
  root : vertex T.root = T'.root
  parent : ∀ e, vertex (T.parent e) = T'.parent (edge e)
  child : ∀ e, vertex (T.child e) = T'.child (edge e)

/-- Stochastic coordinates with the final entry given by normalization. -/
noncomputable def simplex {q : ℕ} (x : Fin (q - 1) → ℝ) (i : Fin q) : ℝ :=
  if h : i.val < q - 1 then x ⟨i.val, h⟩ else 1 - ∑ j, x j

abbrev GMIndex (n q r : ℕ) :=
  Sum (Fin (r - 1)) (Fin r × Sum (Fin (q - 1)) (Edge n × Fin q × Fin (q - 1)))

abbrev GMChart (n q r : ℕ) := GMIndex n q r → ℝ

noncomputable def gmWeight {n q r : ℕ} (x : GMChart n q r) (i : Fin r) : ℝ :=
  simplex (fun j => x (Sum.inl j)) i

noncomputable def gmRoot {n q r : ℕ} (x : GMChart n q r) (i : Fin r)
    (a : Fin q) : ℝ :=
  simplex (fun j => x (Sum.inr (i, Sum.inl j))) a

noncomputable def gmEdge {n q r : ℕ} (x : GMChart n q r) (i : Fin r)
    (e : Edge n) (a b : Fin q) : ℝ :=
  simplex (fun j => x (Sum.inr (i, Sum.inr (e, a, j)))) b

def GMPositive {n q r : ℕ} (x : GMChart n q r) : Prop :=
  (∀ i, 0 < gmWeight x i) ∧ (∀ i a, 0 < gmRoot x i a) ∧
    ∀ i e a b, 0 < gmEdge x i e a b

def GMStochastic {n q r : ℕ} (x : GMChart n q r) : Prop :=
  (∀ i, 0 ≤ gmWeight x i) ∧ (∀ i a, 0 ≤ gmRoot x i a) ∧
    ∀ i e a b, 0 ≤ gmEdge x i e a b

noncomputable def mass {n q : ℕ} (T : Tree n) (rootLaw : Fin q → ℝ)
    (transition : Edge n → Fin q → Fin q → ℝ) (observed : Fin n → Fin q) : ℝ :=
  ∑ hidden : Fin (n - 2) → Fin q,
    let states := Sum.elim observed hidden
    rootLaw (states T.root) *
      ∏ e, transition e (states (T.parent e)) (states (T.child e))

noncomputable def gmLaw {n q r : ℕ} (Ts : Fin r → Tree n) (x : GMChart n q r)
    (observed : Fin n → Fin q) : ℝ :=
  ∑ s, gmWeight x s * mass (Ts s) (gmRoot x s) (gmEdge x s) observed

def GMEquivalent {n q r : ℕ} (Ts Us : Fin r → Tree n) (x y : GMChart n q r) : Prop :=
  ∃ classPerm : Equiv.Perm (Fin r), ∀ i,
    ∃ f : TreeIso (Ts i) (Us (classPerm i)),
    ∃ states : Vertex n → Equiv.Perm (Fin q),
      (∀ a, states (Sum.inl a) = Equiv.refl (Fin q)) ∧
      gmWeight x i = gmWeight y (classPerm i) ∧
      (∀ a, gmRoot x i a = gmRoot y (classPerm i) (states (Ts i).root a)) ∧
      (∀ e a b, gmEdge x i e a b = gmEdge y (classPerm i) (f.edge e)
        (states ((Ts i).parent e) a) (states ((Ts i).child e) b))

abbrev GTRIndex (n : ℕ) :=
  Sum Unit (Fin 2 × Sum (Fin 3) (Sum (Fin 5) (Edge n)))

abbrev GTRChart (n : ℕ) := GTRIndex n → ℝ

noncomputable def gtrWeight {n : ℕ} (x : GTRChart n) (s : Fin 2) : ℝ :=
  if s = 0 then x (Sum.inl ()) else 1 - x (Sum.inl ())

noncomputable def gtrPi {n : ℕ} (x : GTRChart n) (s : Fin 2) (i : Fin 4) : ℝ :=
  simplex (fun j => x (Sum.inr (s, Sum.inl j))) i

/-- Fix the raw exchangeability of the last unordered pair to one before scaling. -/
def gtrExchange {n : ℕ} (x : GTRChart n) (s : Fin 2) (i j : Fin 4) : ℝ :=
  let a := min i.val j.val
  let b := max i.val j.val
  let rate := fun k : Fin 5 => x (Sum.inr (s, Sum.inr (Sum.inl k)))
  if a = 0 ∧ b = 1 then rate 0
  else if a = 0 ∧ b = 2 then rate 1
  else if a = 0 ∧ b = 3 then rate 2
  else if a = 1 ∧ b = 2 then rate 3
  else if a = 1 ∧ b = 3 then rate 4
  else 1

noncomputable def gtrRaw {n : ℕ} (x : GTRChart n) (s : Fin 2) (i j : Fin 4) : ℝ :=
  if i = j then -(∑ k : Fin 4, if i = k then 0 else gtrExchange x s i k * gtrPi x s k)
  else gtrExchange x s i j * gtrPi x s j

noncomputable def gtrQ {n : ℕ} (x : GTRChart n) (s : Fin 2) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => gtrRaw x s i j / (-(∑ k, gtrPi x s k * gtrRaw x s k k))

def gtrLength {n : ℕ} (x : GTRChart n) (s : Fin 2) (e : Edge n) : ℝ :=
  x (Sum.inr (s, Sum.inr (Sum.inr e)))

def GTRPositive {n : ℕ} (x : GTRChart n) : Prop :=
  (∀ s, 0 < gtrWeight x s) ∧ (∀ s a, 0 < gtrPi x s a) ∧
  (∀ s k, 0 < x (Sum.inr (s, Sum.inr (Sum.inl k)))) ∧
  ∀ s e, 0 < gtrLength x s e

noncomputable def gtrLaw {n : ℕ} (Ts : Fin 2 → Tree n) (x : GTRChart n)
    (observed : Fin n → Fin 4) : ℝ :=
  ∑ s, gtrWeight x s *
    mass (Ts s) (gtrPi x s)
      (fun e => NormedSpace.exp (gtrLength x s e • gtrQ x s)) observed

def GTREquivalent {n : ℕ} (Ts Us : Fin 2 → Tree n) (x y : GTRChart n) : Prop :=
  ∃ classPerm : Equiv.Perm (Fin 2), ∀ i,
    ∃ f : TreeIso (Ts i) (Us (classPerm i)),
      gtrWeight x i = gtrWeight y (classPerm i) ∧
      gtrPi x i = gtrPi y (classPerm i) ∧ gtrQ x i = gtrQ y (classPerm i) ∧
      ∀ e, gtrLength x i e = gtrLength y (classPerm i) (f.edge e)

end OneSplit
