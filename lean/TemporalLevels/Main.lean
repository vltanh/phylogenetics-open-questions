module
public import TemporalLevels.Defs
public noncomputable section
namespace TemporalLevels
variable {n : ℕ}

theorem fixedTracks (d : D n) (l : Fin n → ℕ) (dag : acyclic d)
    (rises : ∀ a b, d a b → l a ≤ l b) :
    (∃ p, timed d (fun v => (l v : ℝ)) p) ↔ orders d l := by
  sorry

theorem quotientClock (d : D n) :
    (∃ t, clock d t) ↔ ∃ l : Fin n → ℕ, separated d l ∧ clock d (fun v => (l v : ℝ)) := by
  sorry

theorem searchClocks (d : D n) (dag : acyclic d) :
    (∃ t p, clock d t ∧ timed d t p) ↔
    ∃ l : Fin n → ℕ, separated d l ∧ clock d (fun v => (l v : ℝ)) ∧ orders d l := by
  sorry

theorem releaseTimes (d : D n) (dag : acyclic d) (t : Fin n → ℝ) (p : Drawing n)
    (fits : timed d t p) : ∃ q, planar d q ∧ ∀ a b, d a b →
    StrictMonoOn (fun s => (q.edge a b s).2) (Set.Icc 0 1) := by
  sorry

theorem universalLevelOne (d : D n) (bin : binary d) (level : levelLE d 1) :
    ∃ x : Fin n → ℕ, (∀ v, x v ≤ 4 * leafCount d) ∧
      ∀ t : Fin n → ℝ, clock d t → timed d t (straight (fun v => (x v : ℝ)) t) := by
  sorry

theorem thetaClass : binary theta ∧ treeChild theta ∧ noShortcuts theta ∧
    leafCount theta = 6 ∧ levelLE theta 2 ∧ ¬ levelLE theta 1 := by
  sorry

theorem thetaClock (t : Fin 15 → ℝ) (fits : clock theta t) :
    (∃ p, timed theta t p) ↔ goodOrder t := by
  sorry

theorem thetaStraight (t : Fin 15 → ℝ) (fits : clock theta t) (ok : goodOrder t) :
    ∃ x : Fin 15 → ℝ, timed theta t (straight x t) := by
  sorry

theorem thetaBoundary : (∃ t x, clock theta t ∧ timed theta t (straight x t)) ∧
    (∀ t, clock theta t → contemporaneous theta t → ¬ ∃ p, timed theta t p) := by
  sorry

end TemporalLevels
