module

public import Mathlib

@[expose] public noncomputable section

namespace LikelihoodMST

/-- A probability vector on a finite set. -/
def Law {A : Type} [Fintype A] (p : A → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

/-- Each transition preserves a uniform marginal. -/
def Balanced {E A : Type} [Fintype A] (K : E → A → A → ℝ) : Prop :=
  (∀ e a, Law (K e a)) ∧ ∀ e b, ∑ a, K e a b = 1

/-- Operations for the likelihood at a vertex. A join identifies the
two roots, while a step adds an edge above the previous root. -/
inductive Tree (I E : Type) where
  | here (i : I)
  | join (left right : Tree I E)
  | step (edge : E) (below : Tree I E)

/-- A message conditional on the state at the root of this subtree.
The mask specifies the leaves whose observations are retained. -/
def msg {I E A : Type} [DecidableEq I] [Fintype A] [DecidableEq A]
    (K : E → A → A → ℝ) (x : I → A) (s : Finset I) : Tree I E → A → ℝ
  | .here i, a => if i ∈ s ∧ x i ≠ a then 0 else 1
  | .join t u, a => msg K x s t a * msg K x s u a
  | .step e t, a => ∑ b, K e a b * msg K x s t b

def active {I E : Type} [DecidableEq I] (s : Finset I) : Tree I E → Bool
  | .here i => decide (i ∈ s)
  | .join t u => active s t || active s u
  | .step _ t => active s t

/-- Union of the paths from the root to the retained observations. -/
def paths {I E : Type} [DecidableEq I] [DecidableEq E] (s : Finset I) :
    Tree I E → Finset E
  | .here _ => ∅
  | .join t u => paths s t ∪ paths s u
  | .step e t => if active s t then insert e (paths s t) else ∅

/-- Minimal span of the retained observations. -/
def spanEdges {I E : Type} [DecidableEq I] [DecidableEq E] (s : Finset I) :
    Tree I E → Finset E
  | .here _ => ∅
  | .step _ t => spanEdges s t
  | .join t u => if active s t && active s u then paths s t ∪ paths s u
      else spanEdges s t ∪ spanEdges s u

/-- Column probability with the uniform root factor removed. -/
def mass {I E A : Type} [DecidableEq I] [Fintype A] [DecidableEq A]
    (K : E → A → A → ℝ) (x : I → A) (s : Finset I) (t : Tree I E) : ℝ :=
  ∑ a, msg K x s t a

def loss {I E A J : Type} [DecidableEq I] [Fintype A] [DecidableEq A] [Fintype J]
    (K : E → A → A → ℝ) (X : J → I → A) (s : Finset I) (t : Tree I E) : ℝ :=
  ∑ j, -Real.log (mass K (X j) s t)

/-- An allocation has one budget for the full sample and covers every span. -/
def Allocated {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    (t : Tree I E) (L : Finset I → ℝ) (w : E → ℝ) : Prop :=
  (∀ e, 0 ≤ w e) ∧ (∑ e, w e) = L Finset.univ ∧
    ∀ s, L s ≤ ∑ e ∈ spanEdges s t, w e

/-- Every nontrivial cut through the labels is crossed by a block. -/
def Cover {I : Type} (B : Finset (Finset I)) : Prop :=
  ∀ f : I → Prop, (∃ i j, f i ∧ ¬ f j) → ∃ s ∈ B, ∃ i ∈ s, ∃ j ∈ s, f i ∧ ¬ f j

/-- Terminal connectivity tested by cuts in an undirected multigraph. -/
def Links {G V I : Type} (endpts : G → V × V) (label : I → V) (D : Finset G)
    (s : Finset I) : Prop :=
  ∀ f : V → Prop, (∃ i ∈ s, ∃ j ∈ s, f (label i) ∧ ¬ f (label j)) →
    ∃ g ∈ D, ¬ (f (endpts g).1 ↔ f (endpts g).2)

/-- The power-of-two restricted tree bound stated as a weighted cover. -/
def Restricted {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    (t : Tree I E) (q : ℕ) (ξ : ℝ) : Prop :=
  ∀ w : E → ℝ, (∀ e, 0 ≤ w e) → ∃ B : Finset (Finset I), Cover B ∧
    B.card ≤ Fintype.card I ∧ (∀ s ∈ B, 2 ≤ s.card ∧ s.card ≤ q) ∧
    (∑ s ∈ B, ∑ e ∈ spanEdges s t, w e) ≤ (1 + ξ) * ∑ e, w e

/-- Negative log loss for two strings with d disagreements and k sites. -/
def pairCost (r k d : ℕ) (p : ℝ) : ℝ :=
  -((k - d : ℕ) : ℝ) * Real.log (1-p) - (d : ℝ) * Real.log (p / ((r-1 : ℕ) : ℝ))

def cutoff (r : ℕ) : ℝ := 1 - 1 / (r : ℝ)
def fit (r k d : ℕ) : ℝ := min ((d : ℝ) / k) (cutoff r)
def key (r k d : ℕ) : ℕ := min (r*d) ((r-1)*k)
def weight (r k d : ℕ) : ℝ := pairCost r k d (fit r k d)
def factor (m : ℕ) : ℝ := 2 * (1 - 1/(m : ℝ))

def mismatches {I A J : Type} [Fintype J] [DecidableEq A]
    (X : J → I → A) (g : I × I) : ℕ :=
  (Finset.univ.filter fun j => X j g.1 ≠ X j g.2).card

def around {I : Type} {m : ℕ} (order : Fin m ≃ I) (j : Fin m) : I × I :=
  (order j, order (finRotate m j))

def observations {I E : Type} : Tree I E → Multiset I
  | .here i => {i}
  | .join t u => observations t + observations u
  | .step _ t => observations t

def fittedEntry {I A J : Type} [Fintype J] [DecidableEq A]
    (r k : ℕ) (X : J → I → A) (g : I × I) (j : J) : ℝ :=
  let p := fit r k (mismatches X g)
  if X j g.1 = X j g.2 then 1-p else p / ((r-1 : ℕ) : ℝ)

def branches {I E : Type} : Tree I E → Multiset E
  | .here _ => 0
  | .join t u => branches t + branches u
  | .step e t => {e} + branches t

def symmetric {A : Type} [Fintype A] [DecidableEq A] (θ : ℝ) (a b : A) : ℝ :=
  (if a = b then θ else 0) + (1 - θ) / Fintype.card A

def completeRows {A : Type} [Fintype A] (L : A → A → ℝ) (a b : A) : ℝ :=
  L a b + ((1 - ∑ j, L a j) * (1 - ∑ i, L i b)) / (∑ i, (1 - ∑ j, L i j))

end LikelihoodMST
