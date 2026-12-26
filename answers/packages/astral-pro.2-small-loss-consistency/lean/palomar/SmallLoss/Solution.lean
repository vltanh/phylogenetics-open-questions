import SmallLoss.Defs

namespace SmallLossChallenge

open SmallLoss MeasureTheory

theorem loss_free_root_minimum {v n : ℕ} {G : GeneTree v n} (tree : IsBinaryTree G)
    (original : Edge G) (lossFree : LossFreeSets original) :
    RootMinimum original ∧ ∀ chosen : Edge G, RootMinimum chosen →
      (∀ u : Fin v, persistCost original u = 0 ↔ persistCost chosen u = 0) ∧
      ∀ trip : Fin 3 ↪ Fin v, (∀ i, (G.label (trip i)).isSome) →
        (SpeciationTriple original trip ↔ SpeciationTriple chosen trip) := by
  sorry

theorem expected_quartet_margin {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (fourSpecies : 4 ≤ n) (C : Coupling (Ω := Ω) n) (R : Rates)
    (laws : CouplingLaws C R) (S : Quartet n → Split) (obs : ExactGeneObservations C S)
    (Q : Quartet n) (alt : Split) (different : alt ≠ S Q) :
    delta n R ≤ (∫ x, margin (C.family x) S Q alt ∂C.measure) ∧
      (∫ x, (margin (C.family x) S Q alt)^2 ∂C.measure) ≤ secondBound n R := by
  sorry

theorem failure_probability {Ω T : Type} [MeasurableSpace Ω] [Fintype T] {n k : ℕ}
    (fourSpecies : 4 ≤ n) (C : Coupling (Ω := Ω) n) (R : Rates)
    (laws : CouplingLaws C R) (topology : T → Quartet n → Split)
    (distinguishes : Function.Injective topology) (target : T)
    (obs : ExactGeneObservations C (topology target))
    (candidates : (Fin k → Ω) → Finset T)
    (rootChoice : (xs : Fin k → Ω) → (i : Fin k) → Option (Edge (C.family (xs i)).tree))
    (minimizes : ∀ xs i, AllowedRoot (C.family (xs i)) (rootChoice xs i))
    (containsOnEventFree : ∀ xs, (∃ i, (C.family (xs i)).eventFree) → target ∈ candidates xs)
    (measurable : MeasurableSet {xs | failure C topology target candidates rootChoice xs})
    (positiveK : 0 < k) (positiveGap : 0 < delta n R) :
    ((iidSamples C k) {xs | failure C topology target candidates rootChoice xs}).toReal ≤
      (1 - eventFreeProbability R)^k + secondBound n R / ((k : ℝ) * (delta n R)^2) := by
  sorry

theorem unrestricted_failure_probability {Ω T : Type} [MeasurableSpace Ω] [Fintype T] {n k : ℕ}
    (fourSpecies : 4 ≤ n) (C : Coupling (Ω := Ω) n) (R : Rates)
    (laws : CouplingLaws C R) (topology : T → Quartet n → Split)
    (distinguishes : Function.Injective topology) (target : T)
    (obs : ExactGeneObservations C (topology target))
    (rootChoice : (xs : Fin k → Ω) → (i : Fin k) → Option (Edge (C.family (xs i)).tree))
    (minimizes : ∀ xs i, AllowedRoot (C.family (xs i)) (rootChoice xs i))
    (measurable : MeasurableSet
      {xs | failure C topology target (fun _ => Finset.univ) rootChoice xs})
    (positiveK : 0 < k) (positiveGap : 0 < delta n R) :
    ((iidSamples C k) {xs | failure C topology target (fun _ => Finset.univ) rootChoice xs}).toReal ≤
      secondBound n R / ((k : ℝ) * (delta n R)^2) := by
  sorry

theorem small_loss_interval (n : ℕ) (R : Rates) :
    ∃ positiveThreshold : ℝ, 0 < positiveThreshold ∧
      ∀ μ : ℝ, 0 ≤ μ → μ < positiveThreshold → 0 < delta n { R with loss := μ } := by
  sorry

end SmallLossChallenge
