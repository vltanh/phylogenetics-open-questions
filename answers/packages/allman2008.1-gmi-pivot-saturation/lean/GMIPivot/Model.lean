module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace GMIPivot

abbrev Pattern (n : ℕ) := Fin n → Bool
abbrev Side (n : ℕ) := Finset (Fin n)
def other {n : ℕ} (e : Side n) : Side n := Finset.univ \ e

abbrev Assign {n : ℕ} (e : Side n) := {i : Fin n // i ∈ e} → Bool
abbrev Rows {n : ℕ} (e : Side n) := Assign e
abbrev Columns {n : ℕ} (e : Side n) := Assign (other e)

def pattern {n : ℕ} (e : Side n) (r : Rows e) (c : Columns e) : Pattern n :=
  fun i => if h : i ∈ e then r ⟨i, h⟩
    else c ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩

def constant {n : ℕ} (s : Bool) : Pattern n := fun _ => s

def Observed {n : ℕ} (x : Pattern n) : Prop :=
  x ≠ constant false ∧ x ≠ constant true

abbrev Visible (n : ℕ) := {x : Pattern n // Observed x}

def compatible {n : ℕ} (e f : Side n) : Prop :=
  ∃ a b : Side n, (a = e ∨ a = other e) ∧ (b = f ∨ b = other f) ∧
    Disjoint a b ∧ (other (a ∪ b)).Nonempty

def SplitFamily {n : ℕ} (splits : Finset (Side n)) : Prop :=
  (∀ e ∈ splits, 2 ≤ e.card ∧ 2 ≤ (other e).card) ∧
    ∀ e ∈ splits, ∀ f ∈ splits, e ≠ f → compatible e f

structure Pivot {n : ℕ} (e : Side n) where
  rows : Fin 2 ↪ Rows e
  cols : Fin 2 ↪ Columns e

def IsMixed {ι : Type*} (x : ι → Bool) : Prop :=
  (∃ i, x i = false) ∧ (∃ i, x i = true)

def Pivot.Mixed {n : ℕ} {e : Side n} (p : Pivot e) : Prop :=
  (∀ i, IsMixed (p.rows i)) ∧ ∀ j, IsMixed (p.cols j)

def Pivot.SingleHole {n : ℕ} {e : Side n} (p : Pivot e) (s : Bool) : Prop :=
  (∀ i, p.rows i ≠ (fun _ => s) ∧ p.cols i ≠ (fun _ => s)) ∧
    ∀ i j : Fin 3,
      pattern e (![p.rows 0, p.rows 1, fun _ => s] i)
        (![p.cols 0, p.cols 1, fun _ => s] j) ≠ constant (!s)

def entry {n : ℕ} {K : Type*} (q : Pattern n → K)
    (e : Side n) (r : Rows e) (c : Columns e) : K :=
  q (pattern e r c)

def Pivot.delta {n : ℕ} {K : Type*} [CommRing K] {e : Side n}
    (p : Pivot e) (q : Pattern n → K) : K :=
  let m := entry q e
  m (p.rows 0) (p.cols 0) * m (p.rows 1) (p.cols 1) -
    m (p.rows 0) (p.cols 1) * m (p.rows 1) (p.cols 0)

def Pivot.numeratorAt {n : ℕ} {K : Type*} [CommRing K] {e : Side n}
    (p : Pivot e) (q : Pattern n → K) (r : Rows e) (c : Columns e) : K :=
  let m := entry q e
  let u₀ := m r (p.cols 0) * m (p.rows 1) (p.cols 1) -
    m r (p.cols 1) * m (p.rows 1) (p.cols 0)
  let u₁ := m r (p.cols 1) * m (p.rows 0) (p.cols 0) -
    m r (p.cols 0) * m (p.rows 0) (p.cols 1)
  u₀ * m (p.rows 0) c + u₁ * m (p.rows 1) c

def Pivot.numerator {n : ℕ} {K : Type*} [CommRing K] {e : Side n}
    (p : Pivot e) (q : Pattern n → K) (s : Bool) : K :=
  p.numeratorAt q (fun _ => s) (fun _ => s)

def minor {n : ℕ} {K : Type*} [CommRing K] {e : Side n}
    (q : Pattern n → K) (r : Fin 3 ↪ Rows e) (c : Fin 3 ↪ Columns e) : K :=
  Matrix.det (fun i j : Fin 3 => entry q e (r i) (c j))

def observedMinor {n : ℕ} {e : Side n} (r : Fin 3 ↪ Rows e) (c : Fin 3 ↪ Columns e) :
    Prop := ∀ i j, Observed (pattern e (r i) (c j))

noncomputable def observedEntries {n : ℕ} {K : Type*} [Zero K] (q : Visible n → K) :
    Pattern n → K := by
  classical
  exact fun x => if h : Observed x then q ⟨x, h⟩ else 0

noncomputable def completedEntries {n : ℕ} {K : Type*} (q : Visible n → K) (z : K × K) :
    Pattern n → K := by
  classical
  exact fun x => if h : Observed x then q ⟨x, h⟩
    else if x = constant false then z.1 else z.2

def fullTests {n : ℕ} {K : Type*} [CommRing K]
    (splits : Finset (Side n)) (q : Pattern n → K) : Prop :=
  ∀ e ∈ splits, ∀ (r : Fin 3 ↪ Rows e) (c : Fin 3 ↪ Columns e), minor q r c = 0

def observedTests {n : ℕ} {K : Type*} [CommRing K]
    (splits : Finset (Side n)) (q : Visible n → K) : Prop :=
  ∀ e ∈ splits, ∀ (r : Fin 3 ↪ Rows e) (c : Fin 3 ↪ Columns e),
    observedMinor r c → minor (observedEntries q) r c = 0

abbrev FullRing (n : ℕ) (K : Type*) [CommRing K] := MvPolynomial (Pattern n) K
abbrev ObservedRing (n : ℕ) (K : Type*) [CommRing K] := MvPolynomial (Visible n) K

noncomputable def visibleVar (n : ℕ) (K : Type*) [CommRing K] : Pattern n → ObservedRing n K :=
  observedEntries MvPolynomial.X

noncomputable def inclusion (n : ℕ) (K : Type*) [CommRing K] : ObservedRing n K →+* FullRing n K :=
  (MvPolynomial.rename (fun x : Visible n => x.val)).toRingHom

def IsObservedGenerator {n : ℕ} {K : Type*} [CommRing K]
    (splits : Finset (Side n)) (p : ObservedRing n K) : Prop :=
  ∃ e ∈ splits, ∃ (r : Fin 3 ↪ Rows e) (c : Fin 3 ↪ Columns e),
    observedMinor r c ∧ p = minor (visibleVar n K) r c

noncomputable def selectedIdeal {n : ℕ} (K : Type*) [CommRing K]
    (splits : Finset (Side n)) : Ideal (ObservedRing n K) :=
  Ideal.span {p | IsObservedGenerator splits p}

noncomputable def fullIdeal {n : ℕ} (K : Type*) [CommRing K]
    (splits : Finset (Side n)) : Ideal (FullRing n K) :=
  Ideal.span {p | ∃ e ∈ splits, ∃ (r : Fin 3 ↪ Rows e) (c : Fin 3 ↪ Columns e),
    p = minor MvPolynomial.X r c}

noncomputable def productPivot {n : ℕ} (K : Type*) [CommRing K] (splits : Finset (Side n))
    (pivots : ∀ e : {e : Side n // e ∈ splits}, Pivot e.val) : ObservedRing n K :=
  ∏ e : {e : Side n // e ∈ splits}, (pivots e).delta (visibleVar n K)

end GMIPivot
