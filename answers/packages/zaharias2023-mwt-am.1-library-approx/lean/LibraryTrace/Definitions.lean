module
public import Mathlib

@[expose] public noncomputable section

open scoped BigOperators

namespace LibraryTrace

abbrev Layout (k : ℕ) := Fin k → ℕ

abbrev Weights {k : ℕ} (width : Layout k) :=
  (i j : Fin k) → Fin (width i) → Fin (width j) → ℕ

structure Trace {k : ℕ} (width : Layout k) where
  column : (i : Fin k) → Fin (width i) → ℕ
  increasing : ∀ i, StrictMono (column i)

/-- Assigning all positions to natural-number columns represents an ordered
trace. Unused output indices can be removed. -/
def score {k : ℕ} {width : Layout k} (weights : Weights width)
    (trace : Trace width) : ℕ :=
  ∑ i, ∑ j, if i < j then
    ∑ x, ∑ y, if trace.column i x = trace.column j y then weights i j x y else 0
  else 0

structure Backbone {k : ℕ} (width : Layout k) where
  count : Fin k → ℕ
  slot : (i : Fin k) → Fin (count i) → Fin (width i) → Option ℕ
  increasing : ∀ i r x y p q, x < y → slot i r x = some p → slot i r y = some q → p < q

def coincides (x y : Option ℕ) : Prop := ∃ p, x = some p ∧ y = some p

noncomputable def contribution {k : ℕ} {width : Layout k}
    (backbone : Backbone width) : Weights width := by
  classical
  exact fun i j x y => ∑ a : Fin (backbone.count i), ∑ b : Fin (backbone.count j),
    if coincides (backbone.slot i a x) (backbone.slot j b y) then 1 else 0

noncomputable def libraryWeights {k B : ℕ} {width : Layout k}
    (library : Fin B → Backbone width) : Weights width :=
  fun i j x y => ∑ b, contribution (library b) i j x y

noncomputable def certificate {k : ℕ} {width : Layout k}
    (backbone : Backbone width) (weights : Weights width) : ℚ :=
  ∑ i, ∑ j, if i < j then
    ∑ x, ∑ y,
      ((weights i j x y : ℚ) * (contribution backbone i j x y : ℚ)) /
        ((backbone.count i : ℚ) * (backbone.count j : ℚ))
  else 0

def pickedSlot {k : ℕ} {width : Layout k} (backbone : Backbone width)
    (pick : Fin k → ℕ) (i : Fin k) (x : Fin (width i)) : Option ℕ :=
  if h : pick i < backbone.count i then backbone.slot i ⟨pick i, h⟩ x else none

noncomputable def projectColumns {k : ℕ} {width : Layout k}
    (backbone : Backbone width) (i : Fin k) : Finset (Fin (width i)) := by
  classical
  exact Finset.univ.filter fun x =>
    (∃ j y, i < j ∧ 0 < contribution backbone i j x y) ∨
    (∃ j y, j < i ∧ 0 < contribution backbone j i y x)

def respectsProjection {k : ℕ} {width : Layout k} (backbone : Backbone width)
    (pick : Fin k → ℕ) (trace : Trace width) : Prop :=
  ∀ i j x y, coincides (pickedSlot backbone pick i x) (pickedSlot backbone pick j y) →
    trace.column i x = trace.column j y

end LibraryTrace
