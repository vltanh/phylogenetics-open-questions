module
public import ClockRegions.Inverse
public import ClockRegions.Rate
public import ClockRegions.Coverage
import Mathlib.Tactic
@[expose] public noncomputable section
namespace ClockRegions
open Finset Filter Topology
open scoped Classical

theorem joint_membership {L V P : Type*} [Fintype P]
    (T : TreeChart V P) (h : V → ℝ) (b : L → ℝ) (I : L → P → MatchInterval)
    (hb : ∀ j : L, 0 < b j ∧ b j < 1)
    (hI : ∀ (j : L) (p : P), (I j p).Valid) :
    JointRegion T h b I ↔
      T.WellAged h ∧ ∀ j : L, ∃ r : ℝ, 0 < r ∧
        ∀ p : P, (I j p).Contains (matchProbability (b j) (r * T.pairAges h p)) := by
  constructor
  · rintro ⟨age, fit⟩
    refine ⟨age,fun j => ?_⟩
    obtain ⟨bounds, eq, lin⟩ := fit j
    have nn : ∀ p, 0 ≤ T.pairAges h p := fun p => (age.2.1 _).1
    have val := fun p => inverse_valid _ _ _ (hb j) (hI j p) (eq p)
    obtain ⟨r,hr,bnd⟩ := (eliminate_rate _ _ nn val).mpr lin
    exact ⟨r,hr,fun p => (inverse_iff _ _ _ (hb j) (mul_nonneg hr.le (nn p)) (hI j p)).mp
      ⟨_,eq p,bnd p⟩⟩
  · rintro ⟨age,fit⟩
    refine ⟨age,fun j => ?_⟩
    obtain ⟨r,hr,covered⟩ := fit j
    have nn : ∀ p, 0 ≤ T.pairAges h p := fun p => (age.2.1 _).1
    have inv := fun p => (inverse_iff _ _ _ (hb j) (mul_nonneg hr.le (nn p)) (hI j p)).mpr
      (covered p)
    unfold optionalContains at inv
    choose bounds eq bound using inv
    have val := fun p => inverse_valid _ _ _ (hb j) (hI j p) (eq p)
    exact ⟨bounds,eq,(eliminate_rate _ _ nn val).mp ⟨r,hr,bound⟩⟩

/-- Theorem 3. Joint structural coverage under marginal interval bounds on a finite sample law. -/
theorem joint_coverage {L V P D : Type*} [Fintype L] [Fintype P] [Fintype D]
    (T : TreeChart V P) (h : V → ℝ) (b rates : L → ℝ)
    (I : D → L → P → MatchInterval) (mass : D → ℝ) (errors : L → P → ℝ) (α : ℝ)
    (hh : T.WellAged h)
    (hb : ∀ j : L, 0 < b j ∧ b j < 1)
    (hr : ∀ j : L, 0 < rates j)
    (hI : ∀ (d : D) (j : L) (p : P), (I d j p).Valid)
    (hmass : ∀ d : D, 0 ≤ mass d) (htotal : (∑ d : D, mass d) = 1)
    (hmarginal : ∀ (j : L) (p : P),
      eventMass mass (fun d =>
        ¬ (I d j p).Contains (matchProbability (b j) (rates j * T.pairAges h p)))
        ≤ errors j p)
    (hbudget : (∑ j : L, ∑ p : P, errors j p) ≤ α) :
    1 - α ≤ eventMass mass (fun d => JointRegion T h b (I d)) := by
  exact coverage_bound T h b rates I mass errors α hmass htotal hmarginal hbudget
    (fun d hcover => (joint_membership T h b (I d) hb (hI d)).mpr
      ⟨hh,fun j => ⟨rates j,hr j,hcover j⟩⟩)

end ClockRegions
