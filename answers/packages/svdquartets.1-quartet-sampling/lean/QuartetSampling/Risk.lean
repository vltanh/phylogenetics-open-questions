import QuartetSampling.SecondMoment

namespace QuartetSampling
open Finset

/-- A randomized estimator assigns a subprobability to the represented configurations.
Unassigned probability may correspond to outputs outside the hard family. -/
def Decoder {I D : Type*} [Fintype I] [DecidableEq I] (dec : D → (I → Fin 3) → ℝ) : Prop :=
  (∀ d cfg, 0 ≤ dec d cfg) ∧ (∀ d, ∑ cfg, dec d cfg ≤ 1)

/-- Average error under a uniform prior on all pendant resolutions, conditional on the sample. -/
noncomputable def conditionalError {I D : Type*} [Fintype I] [DecidableEq I]
    (obs : (I → Fin 3) → D) (dec : D → (I → Fin 3) → ℝ) : ℝ :=
  1 - (∑ cfg, dec (obs cfg) cfg) / (Fintype.card (I → Fin 3) : ℝ)

theorem conditionalError_nonneg {I D : Type*} [Fintype I] [DecidableEq I]
    (obs : (I → Fin 3) → D) (dec : D → (I → Fin 3) → ℝ) (hd : Decoder dec) :
    0 ≤ conditionalError obs dec := by
  classical
  have hp : 0 < (Fintype.card (I → Fin 3) : ℝ) := by positivity
  have hsum : (∑ cfg, dec (obs cfg) cfg) ≤ (Fintype.card (I → Fin 3) : ℝ) := by
    calc
      (∑ cfg, dec (obs cfg) cfg) ≤ ∑ _cfg : I → Fin 3, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro cfg _
        calc
          dec (obs cfg) cfg ≤ ∑ c, dec (obs cfg) c :=
            Finset.single_le_sum (fun c _ => hd.1 _ c) (Finset.mem_univ cfg)
          _ ≤ 1 := hd.2 _
      _ = _ := by simp
  unfold conditionalError
  have hdiv : (∑ cfg, dec (obs cfg) cfg) / (Fintype.card (I → Fin 3) : ℝ) ≤ 1 :=
    (div_le_one hp).mpr hsum
  linarith

/-- If one ternary coordinate is unobserved, no randomized estimator can have average
conditional error below 2/3. This includes all tie-breaking and computational procedures. -/
theorem missing_coordinate_error {I D : Type*} [Fintype I] [DecidableEq I]
    (i : I) (obs : (I → Fin 3) → D) (dec : D → (I → Fin 3) → ℝ)
    (hd : Decoder dec)
    (hignore : ∀ c₁ c₂, (∀ j, j ≠ i → c₁ j = c₂ j) → obs c₁ = obs c₂) :
    (2:ℝ)/3 ≤ conditionalError obs dec := by
  classical
  let Rest := {j : I // j ≠ i} → Fin 3
  let e : (I → Fin 3) ≃ Fin 3 × Rest := Equiv.funSplitAt i (Fin 3)
  have hcard : (Fintype.card (I → Fin 3) : ℝ) = 3 * (Fintype.card Rest : ℝ) := by
    exact_mod_cast (show Fintype.card (I → Fin 3) = 3 * Fintype.card Rest by
      simpa using Fintype.card_congr e)
  have hfiber : ∀ rest : Rest,
      (∑ r : Fin 3, dec (obs (e.symm (r,rest))) (e.symm (r,rest))) ≤ 1 := by
    intro rest
    have ho : ∀ r : Fin 3, obs (e.symm (r,rest)) = obs (e.symm (0,rest)) := by
      intro r
      apply hignore
      intro j hj
      simp [e,Equiv.funSplitAt,Equiv.piSplitAt,hj]
    simp_rw [ho]
    let g : Fin 3 → I → Fin 3 := fun r => e.symm (r,rest)
    have hg : Function.Injective g := by
      intro r s h
      have hh := congrArg e h
      simpa [g] using congrArg Prod.fst hh
    calc
      (∑ r, dec (obs (e.symm (0,rest))) (e.symm (r,rest))) =
          ∑ c ∈ Finset.univ.image g, dec (obs (e.symm (0,rest))) c := by
        rw [Finset.sum_image]
        exact fun r _ s _ h => hg h
      _ ≤ ∑ c, dec (obs (e.symm (0,rest))) c := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        intro c _ _
        exact hd.1 _ c
      _ ≤ 1 := hd.2 _
  have hsum : (∑ cfg, dec (obs cfg) cfg) ≤ (Fintype.card Rest : ℝ) := by
    calc
      (∑ cfg, dec (obs cfg) cfg) =
          ∑ rest : Rest, ∑ r : Fin 3, dec (obs (e.symm (r,rest))) (e.symm (r,rest)) := by
        rw [←Equiv.sum_comp e.symm (fun cfg => dec (obs cfg) cfg), Fintype.sum_prod_type]
        exact Finset.sum_comm
      _ ≤ ∑ _rest : Rest, (1:ℝ) := Finset.sum_le_sum (fun rest _ => hfiber rest)
      _ = _ := by simp
  have hp : 0 < (Fintype.card (I → Fin 3) : ℝ) := by positivity
  have hdiv : (∑ cfg, dec (obs cfg) cfg) / (Fintype.card (I → Fin 3) : ℝ) ≤ (1:ℝ)/3 := by
    apply (div_le_iff₀ hp).mpr
    nlinarith
  unfold conditionalError
  linarith

end QuartetSampling
