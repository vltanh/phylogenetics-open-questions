module

public import Mathlib

@[expose] public section

open scoped BigOperators Classical

namespace TkfWordOverlap

abbrev WordBundle (A I : Type) := I → List A
abbrev BundleMass (A I : Type) := WordBundle A I → ℝ
abbrev Observation (A I : Type) (k : ℕ) := I → ℕ × ((Fin k → A) → ℕ)

variable {A I : Type} {v m k : ℕ}

def concatenate (initial : WordBundle A I) (interior : List (WordBundle A I))
    (suffix : WordBundle A I) : WordBundle A I :=
  fun i => initial i ++ (interior.flatMap fun b => b i) ++ suffix i

def anchor (a : A) (h : ℕ) : WordBundle A I :=
  fun _ => List.replicate h a

def wordCount [DecidableEq A] (row : List A) (word : Fin k → A) : ℕ :=
  ((List.range (row.length + 1 - k)).filter
    (fun j => (row.drop j).take k == List.ofFn word)).length

def observe [DecidableEq A] (k : ℕ) (b : WordBundle A I) : Observation A I k :=
  fun i => ((b i).length, wordCount (b i))

abbrev FreeWord (A : Type) (a : A) (h : ℕ) :=
  {w : Fin (h + 1) → A // w (Fin.last h) ≠ a}

abbrev Coordinate (A I : Type) (a : A) (h : ℕ) := I × Option (FreeWord A a h)

def retainedCount [DecidableEq A] (a : A) (h : ℕ) (b : WordBundle A I)
    (j : Coordinate A I a h) : ℕ :=
  match j.2 with
  | none => (b j.1).length
  | some w => wordCount (b j.1) w.1

def hasEnds (a : A) (h : ℕ) (b : WordBundle A I) : Prop :=
  ∀ i, (b i).take h = List.replicate h a ∧
    (b i).drop ((b i).length - h) = List.replicate h a

noncomputable def bundleLaw (P : BundleMass A I) : Prop :=
  (∀ b, 0 ≤ P b) ∧ Summable P ∧ ∑' b, P b = 1

noncomputable def drawsMass (P : BundleMass A I) (xs : Fin m → WordBundle A I) : ℝ :=
  ∏ j, P (xs j)

noncomputable def anchoredMean [DecidableEq A] (a : A) (h m : ℕ)
    (pre post : WordBundle A I) (P : BundleMass A I) (j : Coordinate A I a h) : ℝ :=
  ∑' xs : Fin m → WordBundle A I, drawsMass P xs *
    (retainedCount a h (concatenate pre (List.ofFn xs) post) j : ℝ)

noncomputable def anchoredMass [DecidableEq A] (h m : ℕ)
    (pre post : WordBundle A I) (P : BundleMass A I) (z : Observation A I (h + 1)) : ℝ :=
  ∑' xs : Fin m → WordBundle A I,
    if observe (h + 1) (concatenate pre (List.ofFn xs) post) = z
    then drawsMass P xs else 0

noncomputable def overlap {Z : Type} (p q : Z → ℝ) : ℝ := ∑' z, min (p z) (q z)

structure Rates (A : Type) [Fintype A] where
  insertion : ℝ
  deletion : ℝ
  insertionPos : 0 < insertion
  deletionPos : 0 < deletion
  frequency : A → ℝ
  frequencyPos : ∀ b, 0 < frequency b
  frequencyMass : ∑ b, frequency b = 1
  substitution : A → A → ℝ
  offdiagNonneg : ∀ a b, a ≠ b → 0 ≤ substitution a b
  rowSum : ∀ a, ∑ b, substitution a b = 0
  stationary : ∀ b, ∑ a, frequency a * substitution a b = 0

noncomputable def offdiagRate [Fintype A] [DecidableEq A]
    (r : Rates A) (immortal : Bool) (x y : List A) : ℝ :=
  if x = y then 0 else
    (∑ j ∈ Finset.range (x.length + 1), ∑ b : A,
      if (immortal = true ∨ 0 < j) ∧ x.take j ++ [b] ++ x.drop j = y
      then r.insertion * r.frequency b else 0) +
    (∑ j ∈ Finset.range x.length, if x.take j ++ x.drop (j + 1) = y
      then r.deletion else 0) +
    (∑ j ∈ Finset.range x.length, ∑ b : A,
      match x[j]? with
      | none => 0
      | some a => if x.take j ++ [b] ++ x.drop (j + 1) = y then r.substitution a b else 0)

noncomputable def generator [Fintype A] [DecidableEq A]
    (r : Rates A) (immortal : Bool) (x y : List A) : ℝ :=
  if x = y then -(∑' z, offdiagRate r immortal x z) else offdiagRate r immortal x y

/-- A conservative continuous-time transition kernel for the specified generator. -/
structure Kernel [Fintype A] [DecidableEq A] (r : Rates A) (immortal : Bool) where
  run : ℝ → List A → List A → ℝ
  mass : ∀ t ≥ 0, ∀ x, (∀ y, 0 ≤ run t x y) ∧
    Summable (run t x) ∧ ∑' y, run t x y = 1
  zero : ∀ x y, run 0 x y = if x = y then 1 else 0
  compose : ∀ t ≥ 0, ∀ s ≥ 0, ∀ x y, run (t + s) x y = ∑' z, run t x z * run s z y
  rightDerivative : ∀ x y,
    HasDerivWithinAt (fun t => run t x y) (generator r immortal x y) (Set.Ici 0) 0

structure Tree (I : Type) (v : ℕ) where
  parent : Fin v → Fin (v + 1)
  earlier : ∀ e, (parent e).val < e.val + 1
  tip : I → Fin (v + 1)
  injectiveTip : Function.Injective tip
  tipNonRoot : ∀ i, tip i ≠ 0
  tipsExactly : ∀ u, (∃ i, tip i = u) ↔ ∀ e, parent e ≠ u
  depth : Fin (v + 1) → ℝ
  rootDepth : depth 0 = 0
  positiveDuration : ∀ e, 0 < depth e.succ - depth (parent e)

def duration (T : Tree I v) (e : Fin v) : ℝ :=
  T.depth e.succ - T.depth (T.parent e)

noncomputable def treeBundleMass [Fintype A] [DecidableEq A] [Fintype I]
    (r : Rates A) (immortal : Bool) (K : Kernel r immortal)
    (T : Tree I v) (start : List A → ℝ) (b : WordBundle A I) : ℝ :=
  ∑' assignment : Fin (v + 1) → List A,
    if ∀ i, assignment (T.tip i) = b i then
      start (assignment 0) * ∏ e : Fin v,
        K.run (duration T e) (assignment (T.parent e)) (assignment e.succ)
    else 0

noncomputable def oneLetter [Fintype A] (r : Rates A) : List A → ℝ
  | [a] => r.frequency a
  | _ => 0

noncomputable def foundingMass [Fintype A] (r : Rates A) (m : ℕ) (s : List A) : ℝ :=
  if s.length = m then (s.map r.frequency).prod else 0

noncomputable def countMass [Fintype A] [DecidableEq A] [Fintype I]
    (r : Rates A) (K : Kernel r true) (T : Tree I v) (m k : ℕ)
    (z : Observation A I k) : ℝ :=
  ∑' b : WordBundle A I, if observe k b = z then treeBundleMass r true K T (foundingMass r m) b else 0

noncomputable def familiesMass [Fintype A] [DecidableEq A] [Fintype I]
    (r : Rates A) (K₀ : Kernel r false) (K₁ : Kernel r true)
    (T : Tree I v) (m k : ℕ) (z : Observation A I k) : ℝ :=
  let mortal := treeBundleMass r false K₀ T (oneLetter r)
  let initial := treeBundleMass r true K₁ T (fun s => if s = [] then 1 else 0)
  ∑' b : WordBundle A I, ∑' xs : Fin m → WordBundle A I,
    if observe k (concatenate b (List.ofFn xs) (fun _ => [])) = z then
      initial b * drawsMass mortal xs
    else 0

noncomputable def geometricWeight [Fintype A] (r : Rates A) (m : ℕ) : ℝ :=
  let ratio := r.insertion / r.deletion
  (1 - ratio) * ratio ^ m

noncomputable def stationaryOverlap [Fintype A] [DecidableEq A] [Fintype I]
    {v₀ v₁ : ℕ} (r : Rates A) (K : Kernel r true)
    (T₀ : Tree I v₀) (T₁ : Tree I v₁) (k : ℕ) : ℝ :=
  ∑' m, geometricWeight r m * overlap (countMass r K T₀ m k) (countMass r K T₁ m k)

noncomputable def countEventMass [Fintype A] [DecidableEq A] [Fintype I]
    (r : Rates A) (K : Kernel r true) (T : Tree I v) (m k : ℕ)
    (E : Observation A I k → Prop) : ℝ :=
  ∑' z : Observation A I k, if E z then countMass r K T m k z else 0

noncomputable def stationaryEventMass [Fintype A] [DecidableEq A] [Fintype I]
    (r : Rates A) (K : Kernel r true) (T : Tree I v) (k : ℕ)
    (E : ℕ → Observation A I k → Prop) : ℝ :=
  ∑' m, geometricWeight r m * countEventMass r K T m k (E m)

end TkfWordOverlap
