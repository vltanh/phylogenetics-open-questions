module

public import GraphPruning.Defs
public import Mathlib.Algebra.BigOperators.Field

@[expose] public noncomputable section

namespace GraphPruning.Proof
open Finset

theorem coalescence_generator (x : ℝ) (f : Bool → Bool → ℝ) :
    meanBit x (fun b => f b b) - meanPair x f =
      x * (1 - x) * (f false false + f true true - f false true - f true false) := by
  unfold meanPair meanBit
  ring

theorem one_carrier_generator (x fromZero fromOne selection : ℝ) (f : Bool → ℝ)
    (hu : 0 ≤ fromZero) (hv : 0 ≤ fromOne) :
    (if fromZero + fromOne = 0 then 0 else
       (fromZero + fromOne) * (meanBit (fromZero / (fromZero + fromOne)) f - meanBit x f)) +
    |selection| * (meanPair x (fun a b => f (selectType (decide (0 < selection)) a b)) - meanBit x f) =
      oneCarrierDrift x fromZero fromOne selection * (f true - f false) := by
  have hm : (if fromZero + fromOne = 0 then 0 else
       (fromZero + fromOne) * (meanBit (fromZero / (fromZero + fromOne)) f - meanBit x f)) =
      (fromZero * (1 - x) - fromOne * x) * (f true - f false) := by
    split
    · rename_i h
      have hz : fromZero = 0 := by linarith
      have ho : fromOne = 0 := by linarith
      simp [hz, ho]
    · rename_i h
      unfold meanBit
      field_simp
      ring
  rw [hm]
  by_cases hs : 0 < selection
  · simp [hs, abs_of_pos hs, meanPair, meanBit, selectType, oneCarrierDrift]
    ring
  · simp [hs, abs_of_nonpos (le_of_not_gt hs), meanPair, meanBit, selectType, oneCarrierDrift]
    ring

theorem migration_generator (x y rate : ℝ) (f : Bool → ℝ) :
    rate * (meanBit y f - meanBit x f) =
      rate * (y - x) * (f true - f false) := by
  unfold meanBit
  ring

theorem pulse_generator {m : ℕ} (w x : Fin m → ℝ) (f : Bool → ℝ)
    (hw : ∑ i : Fin m, w i = 1) :
    (∑ i : Fin m, w i * meanBit (x i) f) = meanBit (∑ i : Fin m, w i * x i) f := by
  simp only [meanBit, mul_add, sum_add_distrib, ← mul_assoc, ← sum_mul]
  simp only [mul_sub, mul_one, sum_sub_distrib, hw]

theorem ascertainment_tilt {G : Type*} [Fintype G] (ν keep site : G → ℝ)
    (_hν : ∀ g, 0 ≤ ν g) (hsite : ∀ g, 0 ≤ site g ∧ site g ≤ keep g)
    (ha : 0 < acceptedProbability ν keep) :
    (∑ g : G, (ν g * keep g / acceptedProbability ν keep) * (site g / keep g)) =
      (∑ g : G, ν g * site g) / acceptedProbability ν keep := by
  rw [sum_div]
  apply sum_congr rfl
  intro g _
  by_cases h : keep g = 0
  · have hs := hsite g
    have hs' : site g = 0 := by rw [h] at hs; exact le_antisymm hs.2 hs.1
    simp [hs']
  · field_simp [ha.ne']

end GraphPruning.Proof
