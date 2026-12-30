module

public import AugistLikelihood.CouplingDefs

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset

namespace AugistLikelihood

variable {Ω I : Type*} [Fintype Ω]

/-- `lem:mix` Interpolation of joint laws with fixed marginal constraints. -/
theorem admissibleMixture (features : I → Ω → ℝ) (q : I → ℝ) (lo hi cost : Ω → ℝ)
    (hl : admissible features q lo) (hu : admissible features q hi)
    (x : ℝ) (hx : x ∈ Set.Icc (∑ g, lo g * cost g) (∑ g, hi g * cost g)) :
    ∃ p, admissible features q p ∧ (∑ g, p g * cost g) = x := by
  let l := ∑ g, lo g * cost g
  let u := ∑ g, hi g * cost g
  obtain ⟨hlx,hxu⟩ : l ≤ x ∧ x ≤ u := hx
  rcases (hlx.trans hxu).eq_or_lt with he | he
  · exact ⟨lo,hl,le_antisymm hlx (hxu.trans he.ge)⟩
  let t := (x-l)/(u-l)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hlx) (sub_nonneg.mpr he.le)
  have ht' : 0 ≤ 1-t := sub_nonneg.mpr
    ((div_le_one (sub_pos.mpr he)).mpr (by linarith))
  let p := fun g => (1-t) * lo g + t * hi g
  have lin : ∀ f : Ω → ℝ, (∑ g, p g * f g) =
      (1-t) * (∑ g, lo g * f g) + t * ∑ g, hi g * f g := by
    intro f
    simp [p, add_mul, mul_assoc, sum_add_distrib, mul_sum]
  refine ⟨p,⟨fun g => add_nonneg (mul_nonneg ht' (hl.1 g)) (mul_nonneg ht (hu.1 g)), ?_, ?_⟩, ?_⟩
  · simpa [hl.2.1, hu.2.1] using lin (fun _ => 1)
  · intro i
    rw [lin, hl.2.2, hu.2.2]
    ring
  · rw [lin]
    change (1-t)*l+t*u=x
    dsimp [t]
    have hn := (sub_pos.mpr he).ne'
    field_simp
    ring

/-- `thm:interval` Every finite feasible block model has an attained interval of expectations. -/
theorem attainedInterval (features : I → Ω → ℝ) (q : I → ℝ) (cost : Ω → ℝ)
    (p₀ : Ω → ℝ) (h : admissible features q p₀) :
    ∃ lo hi, admissible features q lo ∧ admissible features q hi ∧
    ∀ x, (∃ p, admissible features q p ∧ (∑ g, p g * cost g) = x) ↔
      x ∈ Set.Icc (∑ g, lo g * cost g) (∑ g, hi g * cost g) := by
  let s := {p | admissible features q p}
  have hn : s.Nonempty := ⟨p₀,h⟩
  have hs : IsClosed s := by
    change IsClosed ({p : Ω → ℝ | ∀ g, 0 ≤ p g} ∩
      ({p : Ω → ℝ | (∑ g, p g) = 1} ∩
        {p : Ω → ℝ | ∀ i, (∑ g, p g * features i g) = q i}))
    simp only [Set.ofPred_forall]
    refine IsClosed.inter (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i))
      (IsClosed.inter (isClosed_eq (by fun_prop) continuous_const)
        (isClosed_iInter fun i => isClosed_eq (by fun_prop) continuous_const))
  have hc : IsCompact s := by
    apply (isCompact_Icc (a := fun _ : Ω => (0:ℝ)) (b := fun _ => 1)).of_isClosed_subset hs
    exact fun p hp => ⟨hp.1, fun g =>
      (single_le_sum (f := p) (fun x _ => hp.1 x) (mem_univ g)).trans hp.2.1.le⟩
  let score := fun p : Ω → ℝ => ∑ g, p g * cost g
  have hf : Continuous score := by unfold score; fun_prop
  obtain ⟨lo,hl,hlo⟩ := hc.exists_isMinOn hn hf.continuousOn
  obtain ⟨hi,hu,hhi⟩ := hc.exists_isMaxOn hn hf.continuousOn
  refine ⟨lo, hi, hl, hu, fun x => ⟨?_,admissibleMixture _ _ _ _ _ hl hu x⟩⟩
  rintro ⟨p,hp,rfl⟩
  exact ⟨hlo hp,hhi hp⟩

variable [Fintype I]

/-- `thm:dual` Additive lower and upper envelopes certify the extrema when attained. -/
theorem dualBounds (features : I → Ω → ℝ) (q : I → ℝ) (p cost : Ω → ℝ)
    (hp : admissible features q p) (a b : ℝ) (u v : I → ℝ)
    (hl : ∀ g, envelope features a u g ≤ cost g)
    (hu : ∀ g, cost g ≤ envelope features b v g) :
    (∑ g, p g * cost g) ∈ Set.Icc (expectedEnvelope q a u) (expectedEnvelope q b v) := by
  have he : ∀ r w, expectedEnvelope q r w = ∑ g, p g * envelope features r w g := by
    intro r w
    simp only [expectedEnvelope, envelope, mul_add, mul_sum, sum_add_distrib,
      ← sum_mul, hp.2.1, one_mul]
    rw [sum_comm]
    refine congrArg _ (sum_congr rfl fun i _ => ?_)
    rw [← hp.2.2, mul_sum]
    exact sum_congr rfl fun g _ => by ring
  rw [he,he]
  exact ⟨sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (hl g) (hp.1 g),
    sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (hu g) (hp.1 g)⟩

end AugistLikelihood
