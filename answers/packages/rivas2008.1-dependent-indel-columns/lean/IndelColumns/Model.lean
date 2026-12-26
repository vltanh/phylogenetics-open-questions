module

public import Mathlib

@[expose] public section

open scoped BigOperators Matrix
open Matrix

namespace IndelColumns

structure WordLaw (S A : Type*) where
  initial : S → ℝ
  transfer : Matrix S S ℝ
  emission : S → A → ℝ
  stop : S → ℝ
  blank : A

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]

def Good (q : WordLaw S A) : Prop :=
  (∀ s, 0 ≤ q.initial s) ∧ (∑ s, q.initial s) = 1 ∧
  (∀ s t, 0 ≤ q.transfer s t) ∧
  (∀ s a, 0 ≤ q.emission s a) ∧ (∀ s, (∑ a, q.emission s a) = 1) ∧
  (∀ s, 0 < q.stop s ∧ (∑ t, q.transfer s t) + q.stop s = 1)

def event (q : WordLaw S A) (a : A) : Matrix S S ℝ :=
  fun s t => q.transfer s t * q.emission t a

noncomputable def latentMatrix (q : WordLaw S A) : List A → Matrix S S ℝ
  | [] => 1
  | a :: as => event q a * latentMatrix q as

noncomputable def wordMass (q : WordLaw S A) (matrix : Matrix S S ℝ) : ℝ :=
  ∑ s, ∑ t, q.initial s * matrix s t * q.stop t

def erase (q : WordLaw S A) (w : List A) : List A := w.filter (fun a => decide (a ≠ q.blank))

noncomputable def fibre (q : WordLaw S A) (visible : List A) : ℝ :=
  ∑' w : {w : List A // erase q w = visible}, wordMass q (latentMatrix q w.val)

noncomputable def closure (q : WordLaw S A) : Matrix S S ℝ :=
  (1 - event q q.blank)⁻¹

noncomputable def series (q : WordLaw S A) (j : ℕ) : Matrix S S ℝ :=
  ∑ l ∈ Finset.range (j + 1), (event q q.blank)^l

noncomputable def interleave (q : WordLaw S A) (c : Matrix S S ℝ) :
    List A → Matrix S S ℝ
  | [] => c
  | a :: as => c * event q a * interleave q c as

variable {O : Type*} [Fintype O] [DecidableEq O]

def originStep (r : O) (p : ℝ) (iota : O → ℝ) (choices : Matrix O O ℝ) :
    Matrix O O ℝ :=
  fun o v => if v = r then (1 - iota o) * p else iota o * choices o v

def originStop (p : ℝ) (iota : O → ℝ) : O → ℝ :=
  fun o => (1 - iota o) * (1 - p)

def rootLengthLaw (r : O) (p : ℝ) (iota : O → ℝ) (choices : Matrix O O ℝ) :
    WordLaw O Bool where
  initial o := if o = r then 1 else 0
  transfer := originStep r p iota choices
  emission v a := if (v = r ↔ a = true) then 1 else 0
  stop := originStop p iota
  blank := false

def originConditions (r : O) (iota : O → ℝ) (choices : Matrix O O ℝ) : Prop :=
  (∀ o, 0 ≤ iota o ∧ iota o < 1) ∧ (∀ o v, 0 ≤ choices o v) ∧
  (∀ o, choices o r = 0 ∧ ((∑ v, choices o v) = 1 ∨ iota o = 0))

def maskStationary (g : ℝ) (x : Bool) : ℝ := if x then g else 1 - g

def maskStep (g l : ℝ) (x y : Bool) : ℝ :=
  (if x = y then l else 0) + (1 - l) * maskStationary g y

abbrev Masks (k : ℕ) := Fin k → Bool

noncomputable def productMask {k : ℕ} (g l : Fin k → ℝ) : Matrix (Masks k) (Masks k) ℝ :=
  fun x y => ∏ i, maskStep (g i) (l i) (x i) (y i)

noncomputable def stationaryMask {k : ℕ} (g : Fin k → ℝ) (x : Masks k) : ℝ :=
  ∏ i, maskStationary (g i) (x i)

noncomputable def treeLaw {k : ℕ} (r : O) (p : ℝ) (iota : O → ℝ)
    (choices : Matrix O O ℝ) (g l : Fin k → ℝ)
    (emit : O × Masks k → A → ℝ) (blank : A) : WordLaw (O × Masks k) A where
  initial s := if s.1 = r then stationaryMask g s.2 else 0
  transfer s t := originStep r p iota choices s.1 t.1 * productMask g l s.2 t.2
  emission := emit
  stop s := originStop p iota s.1
  blank := blank

noncomputable def anchoredTwo {k : ℕ} (p : ℝ) (g l : Fin k → ℝ) :
    Matrix (Masks k) (Masks k) ℝ :=
  fun x y => (1 - p) * p^2 * stationaryMask g x * productMask g l x y

def allDeleted (k : ℕ) : Masks k := fun _ => true

abbrev VisibleMasks (k : ℕ) := {x : Masks k // x ≠ allDeleted k}

noncomputable def erasedTwo {k : ℕ} (p : ℝ) (g l : Fin k → ℝ) :
    Matrix (VisibleMasks k) (VisibleMasks k) ℝ := fun x y =>
  let a := allDeleted k
  let P := productMask g l
  let pi := stationaryMask g
  let q := 1 - p * P a a
  (p * pi x.val + p^2 * pi a * P a x.val / q) *
  (p * P x.val y.val + p^2 * P x.val a * P a y.val / q) *
  ((1 - p) + p * P y.val a * (1 - p) / q)

def openMaskParameters {k : ℕ} (g l : Fin k → ℝ) : Prop :=
  ∀ i, 0 < g i ∧ g i < 1 ∧ 0 < l i ∧ l i < 1

end IndelColumns
