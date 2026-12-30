module

public import SpectralRecovery.SharedFilters

set_option autoImplicit false

@[expose] public section

namespace SpectralRecovery
noncomputable section
open scoped Classical

open Sequence MeasureTheory

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem single_jump_sum (e : ExpEdge) (he : e.Valid) (S : Finset ℝ)
    (hb : e.birth ∈ S) (hd : ∀ d, e.death = some d → d ∈ S) (t : ℝ) (ht : t ∉ S) :
    (∑ u ∈ S, if u < t then e.jump u else 0) = e.coeff t := by
  have hh (x : ℝ) (hx : x ∈ S) :
      (∑ u ∈ S, if u < t then (if x = u then e.amplitude else 0) else 0) =
      (if x < t then e.amplitude else 0) := by
    rw [Finset.sum_eq_single_of_mem x hx]
    · simp
    · intro y _ hy
      simp [Ne.symm hy]
  unfold ExpEdge.jump ExpEdge.coeff
  have hs (u x y : ℝ) : (if u < t then x - y else 0) =
      (if u < t then x else 0) - (if u < t then y else 0) := by split <;> simp
  simp only [hs, Finset.sum_sub_distrib, hh _ hb]
  cases h : e.death with
  | none => simp [ExpEdge.Active, h]
  | some d =>
      have hd' := hd d h
      have hlt := he.2.2 d h
      have hne : t ≠ d := by intro eq; exact ht (eq.symm ▸ hd')
      simp only [Option.some.injEq, hh _ hd', ExpEdge.Active, h]
      split_ifs <;> grind

theorem spectrum_past (E : ι → ExpEdge) (hE : ∀ i, (E i).Valid)
    (r : ℝ) (S : Finset ℝ) (hS : profileEndpoints E ⊆ S) (t : ℝ) (ht : t ∉ S) :
    (∑ u ∈ S, if u < t then spectrum E r u else 0) = rateCoefficient E r t := by
  have hs (u : ℝ) : (if u < t then spectrum E r u else 0) =
      ∑ i, if u < t then (if (E i).rate = r then (E i).jump u else 0) else 0 := by
    by_cases h : u < t <;> simp [h,spectrum]
  simp_rw [hs]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hh : (E i).rate = r
  · simp only [hh, ite_true]
    exact single_jump_sum (E i) (hE i) S (hS (birth_mem_profileEndpoints E i))
      (fun d hd => hS (death_mem_profileEndpoints E i d hd)) t ht
  simp [hh]

theorem spectrum_outside (E : ι → ExpEdge) (r u : ℝ)
    (hu : u ∉ profileEndpoints E) : spectrum E r u = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have hb : (E i).birth ≠ u := by
    intro h
    exact hu (h ▸ birth_mem_profileEndpoints E i)
  have hd : (E i).death ≠ some u := fun h => hu (death_mem_profileEndpoints E i u h)
  simp [ExpEdge.jump, hb, hd]

theorem spectrum_gap (E : ι → ExpEdge) (hE : ∀ i, (E i).Valid)
    (r : ℝ) (S : Finset ℝ) (hS : profileEndpoints E ⊆ S) (a u b : ℝ)
    (ha : a < u) (hb : u < b) (hu : u ∈ S) (ha' : a ∉ S) (hb' : b ∉ S)
    (hgap : ∀ x ∈ S, x ≠ u → x ≤ a ∨ b ≤ x) :
    spectrum E r u = rateCoefficient E r b - rateCoefficient E r a := by
  rw [← spectrum_past E hE r S hS b hb', ← spectrum_past E hE r S hS a ha',
    ← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem u hu]
  · simp [hb, ha.not_gt]
  intro x hx hn
  rcases hgap x hx hn with hx' | hx'
  · have hl : x < a := lt_of_le_of_ne hx' (fun h => ha' (h ▸ hx))
    simp [hl, hl.trans (ha.trans hb)]
  simp [hx'.not_gt, (ha.trans hb).le.trans hx' |>.not_gt]

theorem spectrum_determined (E : ι → ExpEdge) (F : κ → ExpEdge)
    (hE : ∀ i, (E i).Valid) (hF : ∀ j, (F j).Valid)
    (heq : ∀ t, t ∉ profileEndpoints E ∪ profileEndpoints F →
      profileDensity E t = profileDensity F t) (r u : ℝ) :
    spectrum E r u = spectrum F r u := by
  by_cases hr : r ∈ profileRates E ∪ profileRates F
  · let S := profileEndpoints E ∪ profileEndpoints F
    by_cases hu : u ∈ S
    · obtain ⟨a,b,ha,hb,hgap⟩ := finite_endpoint_gap (S.erase u) u (by simp)
      obtain ⟨a',h₁,h₂,h₃⟩ := interval_avoids_finite S a u ha
      obtain ⟨b',h₄,h₅,h₆⟩ := interval_avoids_finite S u b hb
      have hg : ∀ x ∈ S, x ≠ u → x ≤ a' ∨ b' ≤ x := by
        intro x hx hn
        rcases hgap x (Finset.mem_erase.mpr ⟨hn,hx⟩) with h | h
        · exact Or.inl (h.trans h₁.le)
        exact Or.inr (h₅.le.trans h)
      rw [spectrum_gap E hE r S Finset.subset_union_left a' u b' h₂ h₄ hu h₃ h₆ hg,
        spectrum_gap F hF r S Finset.subset_union_right a' u b' h₂ h₄ hu h₃ h₆ hg,
        equal_density_rate_coefficients E F heq h₆ r hr,
        equal_density_rate_coefficients E F heq h₃ r hr]
    rw [spectrum_outside E r u (fun hm => hu (Finset.mem_union_left _ hm)),
      spectrum_outside F r u (fun hm => hu (Finset.mem_union_right _ hm))]
  have hl (i : ι) : (E i).rate ≠ r := fun h =>
    hr (Finset.mem_union_left _ (h ▸ rate_mem_profileRates E i))
  have hh (j : κ) : (F j).rate ≠ r := fun h =>
    hr (Finset.mem_union_right _ (h ▸ rate_mem_profileRates F j))
  simp [spectrum, hl, hh]

theorem same_time_ae (E : ι → ExpEdge) (F : κ → ExpEdge)
    (hE : ∀ i, (E i).Valid) (hF : ∀ j, (F j).Valid) :
    SameTimeLaw E F ↔ profileDensity E =ᵐ[volume] profileDensity F := by
  constructor
  · intro he
    exact ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
      (fun _ _ _ => (profile_integrable E hE).integrableOn)
      (fun _ _ _ => (profile_integrable F hF).integrableOn) (fun s hm _ => he s hm)
  intro he s _
  exact integral_congr_ae (ae_restrict_of_ae he)

theorem same_time_masks (E : ι → ExpEdge) (F : κ → ExpEdge)
    (hE : ∀ i, (E i).Valid) (hF : ∀ j, (F j).Valid) (h : SameTimeLaw E F)
    (ν : ℝ) (w : List Bool) :
    maskLaw (profileDensity E) ν w = maskLaw (profileDensity F) ν w := by
  apply integral_congr_ae
  filter_upwards [(same_time_ae E F hE hF).mp h] with x hx
  rw [hx]

theorem same_time_density (E : ι → ExpEdge) (F : κ → ExpEdge)
    (hE : ∀ i, (E i).Valid) (hF : ∀ j, (F j).Valid)
    (hs : ∀ i, 0 ≤ (E i).birth) (ht : ∀ j, 0 ≤ (F j).birth)
    (h : SameTimeLaw E F) :
    ∀ t, t ∉ profileEndpoints E ∪ profileEndpoints F →
      profileDensity E t = profileDensity F t := by
  apply all_samples_profile E F hE hF hs ht (show (0:ℝ) < 1 by norm_num)
  funext k
  exact same_profile_samples E F hE hF hs ht (by norm_num)
    (fun w _ => same_time_masks E F hE hF h 1 w) k (le_refl k)

theorem spectrum_density (E : ι → ExpEdge) (F : κ → ExpEdge)
    (hE : ∀ i, (E i).Valid) (hF : ∀ j, (F j).Valid)
    (hs : spectrum E = spectrum F) (t : ℝ)
    (ht : t ∉ profileEndpoints E ∪ profileEndpoints F) :
    profileDensity E t = profileDensity F t := by
  let R := profileRates E ∪ profileRates F
  rw [profileDensity_group_rates E R (fun i => Finset.mem_union_left _ (rate_mem_profileRates E i)),
    profileDensity_group_rates F R (fun j => Finset.mem_union_right _ (rate_mem_profileRates F j))]
  apply Finset.sum_congr rfl
  intro r _
  rw [← spectrum_past E hE _ _ Finset.subset_union_left t ht,
    ← spectrum_past F hF _ _ Finset.subset_union_right t ht, hs]

theorem density_time (E : ι → ExpEdge) (F : κ → ExpEdge)
    (hE : ∀ i, (E i).Valid) (hF : ∀ j, (F j).Valid)
    (heq : ∀ t, t ∉ profileEndpoints E ∪ profileEndpoints F →
      profileDensity E t = profileDensity F t) : SameTimeLaw E F := by
  apply (same_time_ae E F hE hF).mpr
  have hn : ∀ᵐ t ∂volume, t ∉ profileEndpoints E ∪ profileEndpoints F := by
    rw [ae_iff]
    simp only [not_not]
    exact (profileEndpoints E ∪ profileEndpoints F).finite_toSet.measure_zero volume
  filter_upwards [hn] with t ht
  exact heq t ht

/-- `thm:invariant` Complete invariant for the two-copy time law in the finite edge model, including shared rates and simultaneous endpoints. -/
theorem time_iff_spectrum (E : ι → ExpEdge) (F : κ → ExpEdge)
    (hE : ∀ i, (E i).Valid) (hF : ∀ j, (F j).Valid)
    (hs : ∀ i, 0 ≤ (E i).birth) (ht : ∀ j, 0 ≤ (F j).birth) :
    SameTimeLaw E F ↔ spectrum E = spectrum F := by
  constructor
  · intro h
    funext r u
    exact spectrum_determined E F hE hF (same_time_density E F hE hF hs ht h) r u
  intro h
  exact density_time E F hE hF (spectrum_density E F hE hF h)

/-- `thm:masks` Within a bounded class of chronological edge profiles, one linked mask law and the signed spectrum determine each other. -/
theorem masks_iff_spectrum (E : ι → ExpEdge) (F : κ → ExpEdge)
    (hE : ∀ i, (E i).Valid) (hF : ∀ j, (F j).Valid)
    (hs : ∀ i, 0 ≤ (E i).birth) (ht : ∀ j, 0 ≤ (F j).birth)
    (hL : Linked E) (hR : Linked F) (ν : ℝ) (hν : 0 < ν) (B : ℕ)
    (hp : Fintype.card ι ≤ B) (hq : Fintype.card κ ≤ B) :
    (∀ w : List Bool, w.length = (2*B-1)*(2*B)-1 →
      maskLaw (profileDensity E) ν w = maskLaw (profileDensity F) ν w) ↔
      spectrum E = spectrum F := by
  constructor
  · intro h
    funext r u
    exact spectrum_determined E F hE hF
      (fixed_mask_profile E F hE hF hs ht hL hR ν hν _ (uniform_bound E F hL hR B hp hq) h) r u
  intro h w _
  exact same_time_masks E F hE hF ((time_iff_spectrum E F hE hF hs ht).mpr h) ν w

theorem jump_mass_formula (E : ι → ExpEdge) (u : ℝ) (R : Finset ℝ)
    (h : profileRates E ⊆ R) :
    jumpMass E u = ∑ r ∈ R, spectrum E r u * (Real.exp (-r*u) / r) := by
  rw [jumpMass, ← Finset.sum_fiberwise_of_maps_to
    (g := fun i => (E i).rate) (t := R) (fun i _ => h (rate_mem_profileRates E i))]
  apply Finset.sum_congr rfl
  intro r _
  rw [spectrum, ← Finset.sum_filter, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [(Finset.mem_filter.mp hi).2]

theorem jump_mass_determined (E : ι → ExpEdge) (F : κ → ExpEdge)
    (hs : spectrum E = spectrum F) (u : ℝ) : jumpMass E u = jumpMass F u := by
  let R := profileRates E ∪ profileRates F
  rw [jump_mass_formula E u R Finset.subset_union_left,
    jump_mass_formula F u R Finset.subset_union_right, hs]

end
end SpectralRecovery
