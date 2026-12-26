module
public import Mathlib

@[expose] public noncomputable section
namespace Bicomb
open scoped Classical BigOperators

abbrev Labels := Finset ℕ
abbrev Hierarchy := Finset Labels
abbrev Word := List (Option ℕ)
abbrev Law := Labels → Hierarchy → ℝ

def fork (x y : Labels) (a b : Hierarchy) : Hierarchy :=
  insert (x ∪ y) (a ∪ b)

/-- All vertex descendant sets, including root and singletons, encode an unordered rooted tree. -/
inductive Binary : Labels → Hierarchy → Prop where
  | leaf (i : ℕ) : Binary {i} {{i}}
  | node {x y : Labels} {a b : Hierarchy} :
      Binary x a → Binary y b → Disjoint x y → Binary (x ∪ y) (fork x y a b)

def restrictTree (h : Hierarchy) (s : Labels) : Hierarchy :=
  (h.image fun u => u ∩ s).filter Finset.Nonempty

def comb (xs : List ℕ) : Hierarchy :=
  (xs.toFinset.image fun x => ({x} : Labels)) ∪
    ((Finset.Icc 2 xs.length).image fun k => (xs.take k).toFinset)

def histories (x : Labels) : List Word :=
  (none :: (x.sort (· ≤ ·)).map some).permutations

def tree (w : Word) : Hierarchy :=
  let left := (w.takeWhile Option.isSome).filterMap id
  let right := (((w.dropWhile Option.isSome).drop 1).filterMap id).reverse
  fork left.toFinset right.toFinset (comb left) (comb right)

/-- Marked word with both sides specified in bottom-first order. -/
def markedWord (left right : List ℕ) : Word :=
  (left.map some) ++ [none] ++ right.reverse.map some

/-- The hierarchy of a root join of the given bottom-first arms. -/
def arms (left right : List ℕ) : Hierarchy :=
  fork left.toFinset right.toFinset (comb left) (comb right)

def eraseTo (w : Word) (s : Labels) : Word :=
  w.filter fun a => match a with
    | none => true
    | some i => decide (i ∈ s)

def eventCount {α : Type} (xs : List α) (event : α → Prop) [DecidablePred event] : ℕ :=
  (xs.filter fun a => decide (event a)).length

def uniformMass {α : Type} (xs : List α) (event : α → Prop) [DecidablePred event] : ℝ :=
  (eventCount xs event : ℝ) / xs.length

def markedLaw (x : Labels) (h : Hierarchy) : ℝ :=
  uniformMass (histories x) (fun w => tree w = h)

def combLaw (x : Labels) (h : Hierarchy) : ℝ :=
  uniformMass (x.sort (· ≤ ·)).permutations (fun w => comb w = h)

def pdaLaw (x : Labels) (h : Hierarchy) : ℝ := by
  classical
  exact if Binary x h then
    1 / ((Finset.range (x.card - 1)).prod fun i => (2*i+1 : ℝ)) else 0

def yuleLaw (x : Labels) (h : Hierarchy) : ℝ := by
  classical
  exact if Binary x h then
    (2 : ℝ)^(x.card-1) /
      (x.card.factorial * ((h.filter fun u => 1 < u.card).prod fun u => (u.card-1 : ℕ)) : ℕ)
    else 0

/-- Finite mass of an event, summing over possible cluster families on x. -/
def mass (p : Law) (x : Labels) (event : Hierarchy → Prop) : ℝ := by
  classical
  exact ∑ h ∈ x.powerset.powerset, if event h then p x h else 0

def ProbabilityLaw (p : Law) : Prop :=
  ∀ x, x.Nonempty → (∀ h, 0 ≤ p x h) ∧
    (∀ h, ¬ Binary x h → p x h = 0) ∧ mass p x (fun _ => True) = 1

def Exchangeable (p : Law) : Prop :=
  ∀ x, x.Nonempty → ∀ h (σ : Equiv.Perm ℕ),
    p (x.image σ) (h.image fun u => u.image σ) = p x h

def SamplingConsistent (p : Law) : Prop :=
  ∀ x s, s.Nonempty → s ⊆ x → ∀ t,
    mass p x (fun h => restrictTree h s = t) = p s t

/-- Factored joint mass plus positive conditioning probability. -/
def Eliminate (p : Law) (x c : Labels) : Prop :=
  0 < mass p x (fun h => c ∈ h) ∧ ∀ t,
    mass p x (fun h => c ∈ h ∧ restrictTree h (x \ c) = t) =
      mass p x (fun h => c ∈ h) * p (x \ c) t

def AllElimination (p : Law) : Prop :=
  ∀ x c, c.Nonempty → c ⊂ x → Eliminate p x c

def PairElimination (p : Law) : Prop :=
  ∀ x c, c.card = 2 → c ⊂ x → Eliminate p x c

def BicombSupport (p : Law) : Prop :=
  ∀ x, x.Nonempty → ∀ h, p x h ≠ 0 → ∃ w ∈ histories x, tree w = h

def SameFamily (p q : Law) : Prop :=
  ∀ x, x.Nonempty → ∀ h, p x h = q x h

/-- Candidate deletion locations in a marked order with `s` survivors. -/
def placements (s c : ℕ) : Finset Labels :=
  (Finset.range (s + c + 1)).powersetCard c

def finalPositions (s c : ℕ) : Labels :=
  (Finset.range c).image (fun i => s + 1 + i)

/-- The location sets where the deleted labels occupy a whole end of the word. -/
def endPlacements (s c : ℕ) : Finset Labels :=
  {Finset.range c, finalPositions s c}

def quartetLabels : Labels := {0,1,2,3}
def fiveLabels : Labels := {0,1,2,3,4}
def balanced : Hierarchy := {{0}, {1}, {2}, {3}, {0,1}, {2,3}, quartetLabels}
def giraffe : Hierarchy := insert fiveLabels (insert {4} balanced)

end Bicomb
