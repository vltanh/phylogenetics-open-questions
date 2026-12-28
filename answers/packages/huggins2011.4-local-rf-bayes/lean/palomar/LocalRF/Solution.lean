import LocalRF.Quartet

namespace LocalRFChallenge

open Finset LocalRF
open scoped symmDiff

variable {I F : Type*} [Fintype I] [DecidableEq I] [Fintype F] [DecidableEq F]

theorem dist_eq_card (T U : Finset F) : dist T U = ((T ∆ U).card : ℝ) := by
  exact LocalRF.dist_eq_card T U

theorem majority_feasible (p : I → ℝ) (trees : I → Finset F)
    (compat : F → F → Prop) (hp : ∀ i, 0 ≤ p i)
    (ht : ∀ i, Feasible compat (trees i)) (A : Finset I) :
    Feasible compat (majority p trees A) := by
  exact LocalRF.majority_feasible p trees compat hp ht A

theorem medianCost_le (p : I → ℝ) (trees : I → Finset F)
    (A : Finset I) (T : Finset F) :
    medianCost p trees A ≤ linearRisk p trees A T := by
  exact LocalRF.medianCost_le p trees A T

theorem linearRisk_eq_iff (p : I → ℝ) (trees : I → Finset F)
    (A : Finset I) (T : Finset F) :
    linearRisk p trees A T = medianCost p trees A ↔ MedianRule p trees A T := by
  exact LocalRF.linearRisk_eq_iff p trees A T

theorem rule_iff_between (p : I → ℝ) (trees : I → Finset F)
    (A : Finset I) (T : Finset F) :
    MedianRule p trees A T ↔
      majority p trees A ⊆ T ∧ T ⊆ weakMajority p trees A := by
  exact LocalRF.rule_iff_between p trees A T

theorem active_clique (trees : I → Finset F) (C : ℝ) (T : Finset F) :
    Clique trees C (active trees C T) := by
  exact LocalRF.active_clique trees C T

theorem optimal_active_certificate (p : I → ℝ) (trees : I → Finset F)
    (compat : F → F → Prop) (hp : ∀ i, 0 ≤ p i)
    (ht : ∀ i, Feasible compat (trees i)) (C : ℝ) (T : Finset F)
    (hopt : Optimal p trees compat C T) :
    MedianRule p trees (active trees C T) T ∧
      (∀ A, envelope p trees C (active trees C T) ≤ envelope p trees C A) := by
  exact LocalRF.optimal_active_certificate p trees compat hp ht C T hopt

theorem optimal_iff_clique_consensus (p : I → ℝ) (trees : I → Finset F)
    (compat : F → F → Prop) (hp : ∀ i, 0 ≤ p i)
    (ht : ∀ i, Feasible compat (trees i)) (C : ℝ) (T : Finset F)
    (_hT : Feasible compat T) :
    Optimal p trees compat C T ↔
      ∃ A, Clique trees C A ∧ MedianRule p trees A T ∧
        ∀ B, Clique trees C B → envelope p trees C A ≤ envelope p trees C B := by
  exact LocalRF.optimal_iff_clique_consensus p trees compat hp ht C T _hT

theorem optimal_observed_ball (p : I → ℝ) (trees : I → Finset F)
    (compat : F → F → Prop) (hp : ∀ i, 0 ≤ p i)
    (ht : ∀ i, Feasible compat (trees i)) (C : ℝ) (hC : 0 < C)
    (j : I) (hpj : 0 < p j) (T : Finset F) (_hT : Feasible compat T)
    (hopt : Optimal p trees compat C T) :
    T ⊆ observed trees ∧ ∃ i, 0 < p i ∧ dist T (trees i) < C := by
  exact LocalRF.optimal_observed_ball p trees compat hp ht C hC j hpj T _hT hopt

theorem retained_mass_monotone (p : I → ℝ) (trees : I → Finset F)
    (C D : ℝ) (hCD : C < D) (A B : Finset I)
    (hC : envelope p trees C A ≤ envelope p trees C B)
    (hD : envelope p trees D B ≤ envelope p trees D A) :
    mass p A ≤ mass p B := by
  exact LocalRF.retained_mass_monotone p trees C D hCD A B hC hD

theorem uniform_mass (A : Finset I) : mass (fun _ : I => (1 : ℝ)) A = (A.card : ℝ) := by
  exact LocalRF.uniform_mass A

theorem phylogenetic_majority {X : Type*} [Fintype X] [DecidableEq X] (anchor : X)
    [Fintype (CanonicalSplit X anchor)] [DecidableEq (CanonicalSplit X anchor)]
    (p : I → ℝ) (trees : I → Finset (CanonicalSplit X anchor))
    (hp : ∀ i, 0 ≤ p i) (ht : ∀ i, Feasible SplitCompatible (trees i)) (A : Finset I) :
    Feasible SplitCompatible (majority p trees A) := by
  exact LocalRF.phylogenetic_majority anchor p trees hp ht A

theorem quartet_star_risk (C : ℝ) :
    risk quartetWeights quartetTrees C ∅ = min 1 C := by
  exact LocalRF.quartet_star_risk C

theorem quartet_binary_risk (C : ℝ) (i : Fin 3) (hC : 0 ≤ C) :
    risk quartetWeights quartetTrees C {i} = (2 / 3 : ℝ) * min 2 C := by
  exact LocalRF.quartet_binary_risk C i hC

theorem quartet_boundary (C : ℝ) (hC : 0 < C) :
    min 1 C ≤ (2 / 3 : ℝ) * min 2 C ↔ (3 / 2 : ℝ) ≤ C := by
  exact LocalRF.quartet_boundary C hC

end LocalRFChallenge
