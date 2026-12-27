module
public import ClockRegions.Blocks
import Mathlib.Tactic
@[expose] public noncomputable section
namespace ClockRegions
open Finset Filter Topology
open scoped Classical

variable {n : ℕ}

private def blockMoment (w x y : Fin n → ℝ) (l : List Term) (i j : ℕ) :=
  ∑ k, w k * x k ^ i * y k ^ j * block l (x k) (y k)

private lemma blockMoment_cons (w x y : Fin n → ℝ) (l : List Term) (t : Term) (i j : ℕ) :
    blockMoment w x y (t :: l) i j =
      t.a * blockMoment w x y l i j + t.b * blockMoment w x y l (i+1) j +
        t.c * blockMoment w x y l i (j+1) := by
  simp only [blockMoment, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  simp only [block, List.map_cons, List.prod_cons, term, pow_succ]
  ring

theorem block_match (w x y v z u : Fin n → ℝ) (m : ℕ)
    (eq : ∀ i j, i+j ≤ m → moment w x y i j = moment v z u i j)
    (l : List Term) (len : l.length ≤ m) :
    (∑ k, w k * block l (x k) (y k)) = ∑ k, v k * block l (z k) (u k) := by
  have aux (ts : List Term) (i j : ℕ) (le : i + j + ts.length ≤ m) :
      blockMoment w x y ts i j = blockMoment v z u ts i j := by
    induction ts generalizing i j with
    | nil =>
      simpa [moment, blockMoment, block] using eq i j (by simpa using le)
    | cons t ts ih =>
      rw [List.length_cons] at le
      rw [blockMoment_cons, blockMoment_cons, ih i j (by omega),
        ih (i+1) j (by omega), ih i (j+1) (by omega)]
  simpa [blockMoment] using aux l 0 0 (by simpa using len)

end ClockRegions
