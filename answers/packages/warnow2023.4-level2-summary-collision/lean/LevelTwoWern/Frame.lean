module
public import LevelTwoWern.Template
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LevelTwoWern
open Finset Filter
open scoped Classical

def port (i : Fin 6) : Fin 8 := ⟨i.val+2, by omega⟩

structure Frame (N : Network) where
  pos : Fin 8 → ℕ
  tip : Fin 6 → ℕ
  pos_inj : Function.Injective pos
  tip_inj : Function.Injective tip
  body : ∀ x, x ∈ N.vertices.erase N.root ↔ (∃ i, pos i = x) ∨ (∃ i, tip i = x)
  tips : ∀ x, x ∈ N.leaves ↔ ∃ i, tip i = x
  internal : ∀ i, pos i ∉ N.leaves
  inner : ∀ i j, UAdj N (pos i) (pos j) ↔ j ∈ template i
  pendant : ∀ i x, UAdj N (tip i) x ↔ x = pos (port i)

end LevelTwoWern
