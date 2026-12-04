import GraphPruning.Defs

open scoped BigOperators
namespace GraphPruning

theorem coalescence_generator (x : ℝ) (f : Bool → Bool → ℝ) :
    meanBit x (fun b => f b b) - meanPair x f =
      x * (1 - x) * (f false false + f true true - f false true - f true false) := by
  sorry

theorem one_carrier_generator (x fromZero fromOne selection : ℝ) (f : Bool → ℝ)
    (hu : 0 ≤ fromZero) (hv : 0 ≤ fromOne) :
    (if fromZero + fromOne = 0 then 0 else
       (fromZero + fromOne) * (meanBit (fromZero / (fromZero + fromOne)) f - meanBit x f)) +
    |selection| * (meanPair x (fun a b => f (selectType (decide (0 < selection)) a b)) - meanBit x f) =
      oneCarrierDrift x fromZero fromOne selection * (f true - f false) := by
  sorry

theorem migration_generator (x y rate : ℝ) (f : Bool → ℝ) :
    rate * (meanBit y f - meanBit x f) =
      rate * (y - x) * (f true - f false) := by
  sorry

theorem pulse_generator {m : ℕ} (w x : Fin m → ℝ) (f : Bool → ℝ)
    (hw : ∑ i : Fin m, w i = 1) :
    (∑ i : Fin m, w i * meanBit (x i) f) = meanBit (∑ i : Fin m, w i * x i) f := by
  sorry

theorem forest_pruning {n : ℕ} (g : Graph n) (obs : Fin n → Option Bool) :
    (∑ fixed : ↥(detached g) → Bool, forestMass g obs fixed) = mass g obs := by
  sorry

theorem yule_pruning_bound (n : ℕ) (q : ℝ) (hmin : 1 / 2 < q) (hmax : q ≤ 1) :
    (∑' births : Fin n → ℕ,
        ∏ a : Fin n, yuleBirthMass q (births a) * 2 ^ births a) =
      (q / (2 * q - 1)) ^ n := by
  sorry

theorem ascertainment_tilt {G : Type*} [Fintype G] (ν keep site : G → ℝ)
    (hν : ∀ g, 0 ≤ ν g) (hsite : ∀ g, 0 ≤ site g ∧ site g ≤ keep g)
    (ha : 0 < acceptedProbability ν keep) :
    (∑ g : G, (ν g * keep g / acceptedProbability ν keep) * (site g / keep g)) =
      (∑ g : G, ν g * site g) / acceptedProbability ν keep := by
  sorry

end GraphPruning
