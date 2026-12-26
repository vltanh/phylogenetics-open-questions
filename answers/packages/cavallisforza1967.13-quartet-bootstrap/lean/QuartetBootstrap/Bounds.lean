module
public import QuartetBootstrap.Certificate
import Mathlib.Tactic
@[expose] public noncomputable section
namespace QuartetBootstrap
open Finset
open scoped Classical

namespace Datum

variable {a : Datum} {b : Bool}

abbrev scale : ℝ := 1000000000000000000

def Fits (n : ℕ) (x : ℝ) (k : ℝ) := n ≤ scale * x ∧ scale * x ≤ n + k

def Close (n : ℕ) (x : ℝ) := |4 * scale * x - n| ≤ 8

def Accurate (a : Datum) (b : Bool) :=
  ∀ r, Fits (a.lo r) (resampled b a.count r) 1

theorem parse (h : a.valid b) :
    a.mass = multiplicity a.count ∧ Accurate a b ∧
    ∀ i, a.tips i + a.tot (partner a.split i) =
      2 * a.pairs i (partner a.split i) + a.tot i := by
  simp only [valid,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1.1.trans a.weight_eq,?_,fun i => h.1.2 i (List.mem_finRange _)⟩
  intro r
  obtain ⟨l,u⟩ := h.1.1.2 r (List.mem_finRange _)
  have low : (a.lo r : ℝ)^2 ≤ (a.rad b r : ℝ)*10^28 := by exact_mod_cast l
  have high : (a.rad b r : ℝ)*10^28 < ((a.lo r : ℝ)+1)^2 := by exact_mod_cast u
  rw [rad_eq]
  have sq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (a.rad b r))
  have pos := Real.sqrt_nonneg (a.rad b r)
  unfold Fits scale
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    linarith only [low,sq]
  · apply le_of_sq_le_sq _ (by positivity)
    linarith only [high,sq]

theorem add {m n : ℕ} {x y u v : ℝ} (l : Fits m x u) (r : Fits n y v) :
    Fits (m+n) (x+y) (u+v) := by
  unfold Fits at *
  rw [Nat.cast_add]
  constructor <;> linarith

theorem sums (h : Accurate a b) (i : Split) :
    Fits (a.opp i) (opposite (resampled b a.count) i) 2 := by
  rw [show (2 : ℝ) = 1+1 by norm_num]
  fin_cases i
  · exact add (h 0) (h 5)
  · exact add (h 1) (h 4)
  · exact add (h 2) (h 3)

theorem pair (h : Accurate a b) (i j : Taxon) :
    Fits (a.pairs i j) (pairDistance (resampled b a.count) i j) 1 := by
  have zero : Fits 0 0 1 := by norm_num [Fits]
  fin_cases i <;> fin_cases j <;>
    norm_num [pairs,pairDistance,first,second,Fin.sum_univ_succ,Fin.reduceFinMk] <;>
    first | exact zero | apply h

theorem totals (h : Accurate a b) (i : Taxon) :
    Fits (a.tot i) (rowTotal (resampled b a.count) i) 4 := by
  have step := add (add (add (pair h i 0) (pair h i 1)) (pair h i 2)) (pair h i 3)
  norm_num at step
  simpa [rowTotal,tot,Fin.sum_univ_succ,add_assoc] using step

theorem tip_range (h : a.valid b) (i : Taxon) :
    let v := pendant (resampled b a.count) a.split i
    (a.tips i : ℝ) - 4 ≤ 4 * scale * v ∧ 4 * scale * v ≤ a.tips i + 6 := by
  obtain ⟨_,ok,e⟩ := parse h
  have eq : (a.tips i : ℝ) + a.tot (partner a.split i) =
      2 * a.pairs i (partner a.split i) + (a.tot i : ℝ) := by exact_mod_cast e i
  have l := pair ok i (partner a.split i)
  have ri := totals ok i
  have rj := totals ok (partner a.split i)
  unfold Fits at l ri rj
  dsimp only [pendant]
  constructor <;> linarith

theorem center_range (h : Accurate a b) (i : Split) :
    let v := signedCentral (resampled b a.count) i
    (a.total : ℝ) - 3 * a.opp i - 6 ≤ 4 * scale * v ∧
      4 * scale * v ≤ (a.total : ℝ) - 3 * a.opp i + 6 := by
  have l := add (add (sums h 0) (sums h 1)) (sums h 2)
  have r := sums h i
  unfold Fits at l r
  dsimp only [signedCentral,total]
  simp only [Fin.sum_univ_three,Nat.cast_add] at *
  constructor <;> linarith

end Datum
end QuartetBootstrap
