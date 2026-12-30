module
public import Mathlib
@[expose] public noncomputable section

namespace InsertionRadius

/-- Input symbols may be indexed by natural numbers. -/
abbrev Word := List Nat
abbrev Family := List Word

def covers (f : Family) (w : Word) : Prop := ∀ t ∈ f, t.Sublist w
def feasible (f : Family) (cap : Nat) : Prop := ∃ x, x.length ≤ cap ∧ covers f x

def anchor (f : Family) : Word :=
  f.foldl (fun a t => if a.length < t.length then t else a) []

def shortestLength (f : Family) : Nat :=
  f.foldl (fun acc t => min acc t.length) (anchor f).length

/-- The reversed prefix represents the positions already consumed in the anchor.
The budget counts further W-only letters affordable after this emission. -/
def scan (budget : Nat) («prefix» : Word) (w t : Word) : List Word :=
  match w, t with
  | _, [] => []
  | [], b :: _ => [«prefix».reverse ++ [b]]
  | a :: as, b :: bs =>
    if a = b then scan budget (a :: «prefix») as bs
    else
      let here := «prefix».reverse ++ b :: a :: as
      match budget with
      | 0 => [here]
      | s+1 => here :: scan s (a :: «prefix») as (b :: bs)
termination_by w.length

def candidates (cap : Nat) (w t : Word) := scan (cap - t.length) [] w t

def missing (f : Family) (w : Word) : Option Word :=
  f.find? (fun t => decide (¬ t.Sublist w))

def visit (f : Family) (cap : Nat) : Nat → Word → Option Word
  | 0, w => if (missing f w).isNone then some w else none
  | j+1, w =>
    match missing f w with
    | none => some w
    | some t => (candidates cap w t).findSome? (visit f cap j)

def solve (f : Family) (cap : Nat) : Option Word :=
  let w := anchor f
  if cap < w.length then none else visit f cap (cap - w.length) w

/-- Number of nodes in the tree when all siblings are examined, including the root. -/
def nodes (f : Family) (cap : Nat) : Nat → Word → Nat
  | 0, _ => 1
  | j+1, w =>
    match missing f w with
    | none => 1
    | some t => 1 + ((candidates cap w t).map (nodes f cap j)).sum

def treeBound (arity depth : Nat) : Nat :=
  ((List.range (depth + 1)).map fun j => arity ^ j).sum

end InsertionRadius

namespace InsertionRadius
open Finset

variable {α β γ : Type} [DecidableEq α] [DecidableEq β]

def represents (K : α → Finset β) (d : ℕ) (F S : Finset α) :=
  ∀ t ∈ F, ∀ q : Finset β, q.card ≤ d → ∃ a ∈ S, K a ∩ q ⊆ K t

def sufficient (F S : Finset α) (accept : α → γ → Prop) :=
  ∀ x, (∀ a ∈ S, accept a x) ↔ ∀ a ∈ F, accept a x

/-- An alignment of cost at most the first argument. -/
inductive Path : ℕ → Word → Word → Prop
  | nil {n} : Path n [] []
  | drop {n u v} (a : ℕ) : Path n u v → Path (n+1) (a::u) v
  | add {n u v} (b : ℕ) : Path n u v → Path (n+1) u (b::v)
  | pair {n i u v a b} : (a = b ∨ 1 ≤ i) → Path n u v → Path (n+i) (a::u) (b::v)

/-- Columns of the comparison, including the destination symbols on the input side. -/
inductive Replay : ℕ → Word → Word → Word → Prop
  | nil : Replay 0 [] [] []
  | drop {n u v w} (a b : ℕ) : Replay n u v w → Replay (n+1) (a::u) (b::v) w
  | add {n u v w} (c : ℕ) : Replay n u v w → Replay (n+1) u v (c::w)
  | pair {n i u v w a b c} : (a = c ∨ 1 ≤ i) → (a = c → b = c) →
      Replay n u v w → Replay (n+i) (a::u) (b::v) (c::w)

def copies (u : Word) (j : ℕ) := (List.replicate j u).flatten

/-- In a periodic region the indices count untouched periods on each side.
A block gives its alignment against the corresponding query power. -/
inductive Slides (u : Word) : ℕ → ℕ → ℕ → Word → Word → Word → Prop
  | gap {a b n x} : Path n (copies u a) x →
      Slides u a b n (copies u a) (copies u b) x
  | move {c n s t} : Replay n s t (copies u c) →
      Slides u 0 0 n s t (copies u c)
  | cat {a b c d n m s t x v w y} : Slides u a b n s t x → Slides u c d m v w y →
      Slides u (a+c) (b+d) (n+m) (s++v) (t++w) (x++y)

/-- A comparison cut into fixed spans, erased groups, and periodic regions.
The second word has the destination's private groups removed. -/
inductive Spans : ℕ → ℕ → Word → Word → Word → Prop
  | fixed {n s t x} : Replay n s t x → Spans 0 n s t x
  | erase {n k s x} : Path n s x → (∀ i, Path i s x → k ≤ i) → Spans k n s x x
  | periodic {u a n s t x} : Slides u a a n s t x → Spans 0 n s t x
  | cat {k l n m s t x v w y} : Spans k n s t x → Spans l m v w y →
      Spans (k+l) (n+m) (s++v) (t++w) (x++y)

def transport (r : ℕ) (s t x : Word) :=
  ∃ k n y, n ≤ r ∧ Path k t y ∧ Spans k n s y x

def windowPeriod (f : ℕ → ℕ) (a l p : ℕ) :=
  ∀ j, j+p < l → f (a+j) = f (a+(j+p))

def primitivePeriod (f : ℕ → ℕ) (p : ℕ) :=
  0 < p ∧ (∀ i, f i = f (i%p)) ∧ ∀ d, 0 < d → d < p → ∃ i < p, f i ≠ f (d+i)

/-- Consume a prefix of deletions followed by the first column emitting c. -/
inductive Emit (c : ℕ) : Word → Word → ℕ → Prop
  | gap (w : Word) : Emit c w w 1
  | head {a i} (w : Word) : (a = c ∨ 1 ≤ i) → Emit c (a::w) w i
  | skip {v w k} (a : ℕ) : Emit c v w k → Emit c (a::v) w (k+1)

/-- Bounded search from residual words and available budgets. -/
def sync {q : ℕ} (A : Finset ℕ) (v : Fin q → Word) (b : Fin q → ℕ) : ℕ → Prop
  | 0 => ∀ i, (v i).length ≤ b i
  | h+1 => (∀ i, (v i).length ≤ b i) ∨ ∃ c ∈ A, ∃ (u : Fin q → Word) (k : Fin q → ℕ),
      (∀ i, Emit c (v i) (u i) (k i) ∧ k i ≤ b i) ∧ sync A u (fun i => b i - k i) h

abbrev Label := ℕ × ℕ
abbrev Link := Label × Label
abbrev Vote := Label × ℕ
abbrev Row := Vote ⊕ (Link ⊕ ℕ)
abbrev Letter := Label ⊕ Row
abbrev Text := ℕ → Letter
abbrev Pairs := Finset (ℕ × ℕ)

def aligned (l m : ℕ) (a : Pairs) :=
  a ⊆ range l ×ˢ range m ∧ ∀ p ∈ a, ∀ q ∈ a, p.1 < q.1 ↔ p.2 < q.2

def exactPairs (x y : Text) (a : Pairs) := a.filter fun p => x p.1 = y p.2

def expense (l m : ℕ) (x y : Text) (a : Pairs) := l+m-a.card-(exactPairs x y a).card

open Classical in
def costs (l m : ℕ) (x y : Text) :=
  (((range l ×ˢ range m).powerset).filter (aligned l m)).image (expense l m x y)

theorem costs_ne (l m : ℕ) (x y : Text) : (costs l m x y).Nonempty :=
  ⟨_,mem_image.mpr ⟨∅,by simp [aligned],rfl⟩⟩

def edit (l m : ℕ) (x y : Text) := (costs l m x y).min' (costs_ne l m x y)

def votes (m : ℕ) (V : Finset ℕ) (b : ℕ) := (range m ×ˢ V) ×ˢ range b

def corpus (m : ℕ) (V : Finset ℕ) (E : Finset Link) (b n : ℕ) :=
  (votes m V b).disjSum (E.disjSum (range n))

def rowText (r : Row) (i : ℕ) : Letter :=
  match r with
  | .inl (u,_) => if i = u.1 then .inl u else .inr r
  | .inr (.inl (u,v)) => if i = u.1+1 then .inl u else if i = v.1+1 then .inl v else .inr r
  | .inr (.inr _) => .inr r

def priced (l m : ℕ) (x : Text) (S : Finset Row) := ∑ r ∈ S, edit l m x (rowText r)

def choiceText (f : ℕ → ℕ) : Text := fun i => .inl (i,f i)
def assignment (m : ℕ) (V : Finset ℕ) (f : ℕ → ℕ) := ∀ i < m, f i ∈ V

def pairOK (m : ℕ) (V : Finset ℕ) (e : Link) :=
  e.1.1 < e.2.1 ∧ e.2.1+1 < m ∧ e.1.2 ∈ V ∧ e.2.2 ∈ V

def earns (f : ℕ → ℕ) (e : Link) : Prop := f e.1.1 = e.1.2 ∧ f e.2.1 = e.2.2

instance (f : ℕ → ℕ) (e : Link) : Decidable (earns f e) := by unfold earns; infer_instance

def earned (E : Finset Link) (f : ℕ → ℕ) := (E.filter (earns f)).card

abbrev Edges := Finset (ℕ × ℕ)

def pairsOf (k : ℕ) : Edges := ((range k) ×ˢ (range k)).filter fun p => p.1 < p.2

def picked (k : ℕ) (V : Finset ℕ) (G : Edges) : Prop :=
  ∃ f : ℕ → ℕ, (∀ i < k, f i ∈ V) ∧ ∀ i j, i < j → j < k → (f i,f j) ∈ G

def edgeList (k : ℕ) (V : Finset ℕ) (G : Edges) : Finset Link :=
  ((range k ×ˢ V) ×ˢ (range k ×ˢ V)).filter fun e =>
    e.1.1 < e.2.1 ∧ (e.1.2,e.2.2) ∈ G

def multiplicity (m : ℕ) (E : Finset Link) := m*(E.card+1)+1
def padding (m : ℕ) (E : Finset Link) := (m+1)*(multiplicity m E + (E.card+1))+1

def instanceRows (k : ℕ) (V : Finset ℕ) (G : Edges) :=
  let E := edgeList k V G
  corpus (k+1) V E (multiplicity (k+1) E) (padding (k+1) E)

def choiceBudget (k : ℕ) (V : Finset ℕ) (G : Edges) (l : ℕ) (x : Text) :=
  priced l (k+1) x (instanceRows k V G) +
    ((k+1)*multiplicity (k+1) (edgeList k V G) + (pairsOf k).card) ≤ (instanceRows k V G).card*(k+1)

end InsertionRadius
