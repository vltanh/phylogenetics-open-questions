module
public import LibraryTrace.Definitions
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LibraryTrace
open Finset Filter
open scoped Classical

structure Projection {k : ℕ} {width : Layout k} (b : Backbone width) where
  col : (i : Fin k) → Fin (width i) → ℕ
  inc : ∀ i, StrictMonoOn (col i) (projectColumns b i : Set _)

def markedScore {k : ℕ} {width : Layout k} (b : Backbone width) (p : Projection b) : ℕ :=
  ∑ i, ∑ j, if i < j then
    ∑ x, ∑ y, if p.col i x = p.col j y then contribution b i j x y else 0
  else 0

end LibraryTrace
