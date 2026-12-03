import QuasiShadows.Model

open QuasiShadows

namespace QuasiShadowsChallenge

theorem restrict_assign_free_bit {n : ℕ} (V : Mask n → Cost) (A B : Mask n)
    (i : Fin n) (freeOne : i ∉ A) (freeZero : i ∉ B) :
    restrictionMin V A B =
      min (restrictionMin V (insert i A) B) (restrictionMin V A (insert i B)) := by
  sorry

theorem extend_downward_min {n : ℕ} (J : Mask n → Mask n → Cost) (A B : Mask n) :
    downwardMin J A B = min (J A B)
      (min (A.inf (fun i => downwardMin J (A.erase i) B))
           (B.inf (fun j => downwardMin J A (B.erase j)))) := by
  sorry

theorem exact_layer_transform {n : ℕ} (g : Fin n → Fin n → ℕ)
    (V : Mask n → Cost) (q : Mask n) :
    transformed g V q = Finset.univ.inf (fun p => minusCredit (V p) (agreementCredit g p q)) := by
  sorry

theorem conditioned_join {n : ℕ} (I : Instance n) (resets : Bool)
    (A : Set (State n)) (s : State n) :
    through I resets A s = forward I resets A s + backward I resets A s := by
  sorry

theorem reset_erasure {n : ℕ} (I : Instance n) (A : Set (State n)) (P : Path n)
    (valid : complete I true start P) (allowed : inside A start P) :
    let Q := P.filter (fun q => !q.isEmpty)
    complete I false start Q ∧ inside A start Q ∧ pathCost I start Q ≤ pathCost I start P := by
  sorry

theorem projection_slack {n : ℕ} (I : Instance n) (H P : Path n)
    (S T : Mask n) (hS : 2 ≤ S.card) (incl : S ⊆ T)
    (incumbent : complete I false start H)
    (valid : complete (restrict I T) false start P)
    (optimal : (pathCost (restrict I T) start P : Cost) = standalone I T) :
    (pathCost (restrict I S) start (project S P) : Cost) ≤ standalone I S + (slack I H S.card : Cost) := by
  sorry

theorem restricted_optimum {n : ℕ} (I : Instance n) (H : Path n)
    (incumbent : complete I false start H)
    (Y : Mask n → Set (State n)) (calc : calculatedShadows I H Y)
    (S : Mask n) (hS : 2 ≤ S.card) :
    optimum (restrict I S) true (candidate Y S) = standalone I S ∧
      optimum (restrict I S) false (candidate Y S) = standalone I S := by
  sorry

theorem keeps_every_optimal_projection {n : ℕ} (I : Instance n) (H P : Path n)
    (incumbent : complete I false start H)
    (Y : Mask n → Set (State n)) (calc : calculatedShadows I H Y)
    (S T : Mask n) (hS : 2 ≤ S.card) (incl : S ⊆ T)
    (valid : complete (restrict I T) false start P)
    (optimal : (pathCost (restrict I T) start P : Cost) = standalone I T) :
    inside (Y S) start (project S P) := by
  sorry

end QuasiShadowsChallenge
