module

public import TemperingBarriers.Products

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace TemperingBarriers

variable {W X I : Type*} [MeasurableSpace W]

/-- A first-exit union bound on an arbitrary trajectory probability space.
It does not assume a finite state space or a pointwise Metropolis acceptance bound. -/
theorem trajectory_escape (μ : Measure W) [IsFiniteMeasure μ]
    (A E : ℕ → Set W) (q : ℝ)
    (hstep : ∀ n, A n \ A (n + 1) ⊆ E (n + 1))
    (hE : ∀ n, μ.real (E (n + 1)) ≤ q * μ.real (A 0))
    (n : ℕ) : μ.real (A 0 \ A n) ≤ (n : ℝ) * q * μ.real (A 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsub : A 0 \ A (n + 1) ⊆ (A 0 \ A n) ∪ E (n + 1) := by
      intro ω hω
      by_cases hmid : ω ∈ A n
      · exact Or.inr (hstep n ⟨hmid, hω.2⟩)
      · exact Or.inl ⟨hω.1, hmid⟩
    calc
      μ.real (A 0 \ A (n + 1)) ≤ μ.real ((A 0 \ A n) ∪ E (n + 1)) :=
        measureReal_mono hsub
      _ ≤ μ.real (A 0 \ A n) + μ.real (E (n + 1)) := measureReal_union_le _ _
      _ ≤ (n : ℝ) * q * μ.real (A 0) + q * μ.real (A 0) := add_le_add ih (hE n)
      _ = ((n + 1 : ℕ) : ℝ) * q * μ.real (A 0) := by push_cast; ring

theorem conditional_survival (μ : Measure W) [IsFiniteMeasure μ]
    (A E : ℕ → Set W) (q : ℝ)
    (hA : ∀ n, MeasurableSet (A n)) (hp : 0 < μ.real (A 0))
    (hstep : ∀ n, A n \ A (n + 1) ⊆ E (n + 1))
    (hE : ∀ n, μ.real (E (n + 1)) ≤ q * μ.real (A 0))
    (n : ℕ) :
    1 - (n : ℝ) * q ≤ conditionalEvent μ (A 0) (A n) := by
  have he := trajectory_escape μ A E q hstep hE n
  have hs := measureReal_inter_add_sdiff (μ := μ) (s := A 0) (hA n)
  unfold conditionalEvent
  apply (le_div_iff₀ hp).mpr
  nlinarith

variable [Fintype I] [DecidableEq I] [MeasurableSpace X]

/-- The cold-coordinate event itself witnesses slow convergence. The process
starts from the product stationary law conditioned on all replicas lying in A. -/
theorem coupled_cold_bias (μ : Measure W) [IsProbabilityMeasure μ]
    (ν : I → Measure X) [∀ i, IsProbabilityMeasure (ν i)]
    (Y : ℕ → W → I → X) (A C : Set X) (R : X → X → Prop) (r : I → ℝ)
    (hA : MeasurableSet A) (hC : MeasurableSet C)
    (hY : ∀ n, Measurable (Y n))
    (hlaw : ∀ n, μ.map (Y n) = Measure.pi ν)
    (hmove : ∀ ω n, replicaStep R (Y n ω) (Y (n + 1) ω))
    (hR : ∀ x ∈ A, ∀ y, R x y → y ∉ A → y ∈ C)
    (hr : ∀ i, (ν i).real C ≤ r i * (ν i).real A)
    (hp : 0 < ∏ i, (ν i).real A)
    (cold : I) (hcold : (ν cold).real A ≤ 1 / 2) (n : ℕ) :
    1 / 2 - (n : ℝ) * (∑ i, r i) ≤
      conditionalEvent μ (atTime Y (allIn A) 0)
        (atTime Y {x | x cold ∈ A} n) - (ν cold).real A := by
  let S := allIn (I := I) A
  let E := exitLayer (I := I) A C
  have hS : MeasurableSet S := measurable_allIn hA
  have hE : MeasurableSet E := measurable_exitLayer hA hC
  have hmassS (t : ℕ) : μ.real (atTime Y S t) = (Measure.pi ν).real S := by
    rw [← hlaw t]
    exact (map_measureReal_apply (hY t) hS).symm
  have hmassE (t : ℕ) : μ.real (atTime Y E t) = (Measure.pi ν).real E := by
    rw [← hlaw t]
    exact (map_measureReal_apply (hY t) hE).symm
  have hpS : 0 < μ.real (atTime Y S 0) := by
    rw [hmassS, allIn_mass]
    exact hp
  have hsurv : 1 - (n : ℝ) * (∑ i, r i) ≤
      conditionalEvent μ (atTime Y S 0) (atTime Y S n) := by
    apply conditional_survival μ (atTime Y S) (atTime Y E) (∑ i, r i)
      (fun t => hS.preimage (hY t)) hpS
    · intro t ω hω
      exact replica_exit hR (hmove ω t) hω.1 hω.2
    · intro t
      rw [hmassE, hmassS]
      exact exitLayer_mass_bound ν hr
  have hinc : atTime Y S 0 ∩ atTime Y S n ⊆
      atTime Y S 0 ∩ atTime Y {x | x cold ∈ A} n := by
    intro ω hω
    exact ⟨hω.1, mem_allIn.mp hω.2 cold⟩
  have hmono : conditionalEvent μ (atTime Y S 0) (atTime Y S n) ≤
      conditionalEvent μ (atTime Y S 0) (atTime Y {x | x cold ∈ A} n) := by
    exact div_le_div_of_nonneg_right (measureReal_mono hinc) (le_of_lt hpS)
  dsimp [S] at hsurv hmono
  linarith

end TemperingBarriers
