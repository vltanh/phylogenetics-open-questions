import StrandFibres.FourState

namespace StrandFibresChallenge

open StrandFibres
open scoped Topology

variable {ι : Type*} [Fintype ι]

theorem observation_invariant (σ : Equiv.Perm ι) (hσ : Function.Involutive σ)
    (t : ℝ) (M : Model ι) (hd : 1 - 2 * t ≠ 0)
    (hn : ∀ i, numerator σ t M.root i ≠ 0) :
    ∀ j k, observation (perturb σ t M) j k = observation M j k := by
  exact StrandFibres.observation_invariant σ hσ t M hd hn

theorem perturb_interior (c σ : Equiv.Perm ι)
    (hσ : Function.Involutive σ) (hcomm : ∀ i, σ (c i) = c (σ i))
    (M : Model ι) (hM : Interior c M) (hcompat : RatioCompatible c σ M.root)
    (m t : ℝ) (hb : InteriorBudget M m) (ht : SmallParameter m t) :
    Interior c (perturb σ t M) ∧
      ∀ j k, observation (perturb σ t M) j k = observation M j k := by
  exact StrandFibres.perturb_interior c σ hσ hcomm M hM hcompat m t hb ht

theorem perturb_not_relabelled (σ : Equiv.Perm ι)
    (hσ : Function.Involutive σ) (hmoved : ∃ i, σ i ≠ i)
    (M : Model ι) (hA : RowIndependent M.left)
    (s t : ℝ) (hs : s < 1 / 4) (ht : t < 1 / 4) (hne : s ≠ t) :
    ¬ Relabelled (perturb σ t M) (perturb σ s M) := by
  exact StrandFibres.perturb_not_relabelled σ hσ hmoved M hA s t hs ht hne

theorem exceptional_family (M : Model DNA) (hM : Interior complement M)
    (hc : Collision M.root) :
    ∃ (σ : Equiv.Perm DNA) (m : ℝ),
      Function.Involutive σ ∧ InteriorBudget M m ∧
      (∀ t, SmallParameter m t →
        Interior complement (perturb σ t M) ∧
          ∀ j k, observation (perturb σ t M) j k = observation M j k) ∧
      (∀ s t, SmallParameter m s → SmallParameter m t → s ≠ t →
        ¬ Relabelled (perturb σ t M) (perturb σ s M)) ∧
      (∀ t, SmallParameter m t → ¬ Relabelled (perturb σ t M) M) ∧
      (∀ η, 0 < η → ∃ t, SmallParameter m t ∧ t < η) := by
  exact StrandFibres.exceptional_family M hM hc

theorem perturb_tendsto (σ : Equiv.Perm ι) (M : Model ι)
    (hp : ∀ i, M.root i ≠ 0) :
    (∀ i, Filter.Tendsto (fun t : ℝ => (perturb σ t M).root i)
      (𝓝 0) (𝓝 (M.root i))) ∧
    (∀ i j, Filter.Tendsto (fun t : ℝ => (perturb σ t M).left i j)
      (𝓝 0) (𝓝 (M.left i j))) ∧
    (∀ i j, Filter.Tendsto (fun t : ℝ => (perturb σ t M).right i j)
      (𝓝 0) (𝓝 (M.right i j))) := by
  exact StrandFibres.perturb_tendsto σ M hp

theorem extended_observation_invariant {α β : Type*}
    (σ : Equiv.Perm ι) (hσ : Function.Involutive σ)
    (t : ℝ) (M : Model ι) (hd : 1 - 2 * t ≠ 0)
    (hn : ∀ i, numerator σ t M.root i ≠ 0)
    (K : ι → α → ℝ) (L : ι → β → ℝ) :
    ∀ x y, extendedObservation (perturb σ t M) K L x y =
      extendedObservation M K L x y := by
  exact StrandFibres.extended_observation_invariant σ hσ t M hd hn K L

theorem collision_iff_not_asymmetric (p : DNA → ℝ) (hp : ∀ i, 0 < p i) :
    Collision p ↔ ¬ CompositionallyAsymmetric p := by
  exact StrandFibres.collision_iff_not_asymmetric p hp

end StrandFibresChallenge
