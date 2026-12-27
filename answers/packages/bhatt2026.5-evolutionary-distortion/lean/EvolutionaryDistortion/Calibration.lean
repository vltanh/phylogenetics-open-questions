import EvolutionaryDistortion.Range

noncomputable section
open Set
namespace EvolutionaryDistortion

variable {I : Type*} [Fintype I] [Nonempty I]

/-- Sign-straddling is the exact normalization property used by the range argument. -/
theorem straddling_calibration (g : ℝ → ℝ) (L H a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : SecantBounds g L H a b)
    (u v : I → ℝ) (hu : InInterval L H u) (hv : InInterval L H v)
    (hcross : Straddles u v) :
    a*tropical u v ≤ tropical (g ∘ u) (g ∘ v) ∧
      tropical (g ∘ u) (g ∘ v) ≤ b*tropical u v := by
  obtain ⟨p, hp⟩ := finiteMax_attained (fun i => u i-v i)
  obtain ⟨q, hq⟩ := finiteMax_attained (fun i => -(u i-v i))
  have hmax : ∀ i, u i-v i ≤ u p-v p := by
    intro i; simpa only [hp] using le_finiteMax (fun k => u k-v k) i
  have hmin : ∀ i, u q-v q ≤ u i-v i := by
    intro i
    have h := le_finiteMax (fun k => -(u k-v k)) i
    rw [hq] at h
    linarith
  have hp0 : v p ≤ u p := by
    obtain ⟨i, hi⟩ := hcross.2
    have := hmax i
    linarith
  have hq0 : u q ≤ v q := by
    obtain ⟨i, hi⟩ := hcross.1
    have := hmin i
    linarith
  have hdist : tropical u v = (u p-v p)-(u q-v q) := by
    simp only [tropical, spread, hp, hq]
    ring
  have hupper : ∀ i, g (u i)-g (v i) ≤ b*(u p-v p) := by
    intro i
    by_cases hi : v i ≤ u i
    · have h := (hs (v i) (u i) (hv i).1 hi (hu i).2).2
      have h' := mul_le_mul_of_nonneg_left (hmax i) hb
      linarith
    · have hi' : u i ≤ v i := le_of_not_ge hi
      have h := (hs (u i) (v i) (hu i).1 hi' (hv i).2).1
      have h₁ : 0 ≤ a*(v i-u i) := mul_nonneg ha (sub_nonneg.mpr hi')
      have h₂ : 0 ≤ b*(u p-v p) := mul_nonneg hb (sub_nonneg.mpr hp0)
      linarith
  have hlower : ∀ i, b*(u q-v q) ≤ g (u i)-g (v i) := by
    intro i
    by_cases hi : u i ≤ v i
    · have h := (hs (u i) (v i) (hu i).1 hi (hv i).2).2
      have h' := mul_le_mul_of_nonneg_left (hmin i) hb
      linarith
    · have hi' : v i ≤ u i := le_of_not_ge hi
      have h := (hs (v i) (u i) (hv i).1 hi' (hu i).2).1
      have h₁ : 0 ≤ a*(u i-v i) := mul_nonneg ha (sub_nonneg.mpr hi')
      have h₂ : b*(u q-v q) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb (sub_nonpos.mpr hq0)
      linarith
  constructor
  · have h₁ := (hs (v p) (u p) (hv p).1 hp0 (hu p).2).1
    have h₂ := (hs (u q) (v q) (hu q).1 hq0 (hv q).2).1
    have h₃ := sub_le_spread (fun i => g (u i)-g (v i)) p q
    change _ ≤ tropical (g ∘ u) (g ∘ v) at h₃
    rw [hdist]
    nlinarith
  · apply spread_le
    intro i j
    have h₁ := hupper i
    have h₂ := hlower j
    rw [hdist]
    dsimp [Function.comp_def]
    nlinarith

/-- This applies to all pair-coordinate vectors, hence to every number of taxa. -/
theorem common_diameter_calibration (g : ℝ → ℝ) (L H a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : SecantBounds g L H a b)
    (u v : I → ℝ) (hu : InInterval L H u) (hv : InInterval L H v)
    (hdiam : finiteMax u = finiteMax v) :
    a*tropical u v ≤ tropical (g ∘ u) (g ∘ v) ∧
      tropical (g ∘ u) (g ∘ v) ≤ b*tropical u v := by
  exact straddling_calibration g L H a b ha hb hs u v hu hv (common_diameter_straddles u v hdiam)

/-- Three-leaf trees already force every scalar bound; the calibration is sharp. -/
theorem calibration_iff_secants (g : ℝ → ℝ) (L H a b : ℝ)
    (hL : 0 ≤ L) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hg : MonotoneOn g (Icc L H)) :
    Calibration3 g L H a b ↔ SecantBounds g L H a b := by
  constructor
  · intro hc s t hLs hst htH
    have hsH := hst.trans htH
    have hLt := hLs.trans hst
    have h := hc (cherry s H) (cherry t H)
      (cherry_ultra (hL.trans hLs) hsH) (cherry_ultra (hL.trans hLt) htH)
      (cherry_interval hLs hsH) (cherry_interval hLt htH) (cherry_max hsH) (cherry_max htH)
    have hgt : g s ≤ g t := hg ⟨hLs, hsH⟩ ⟨hLt, htH⟩ hst
    simpa [map_cherry, tropical_cherries, abs_of_nonpos (sub_nonpos.mpr hst),
      abs_of_nonpos (sub_nonpos.mpr hgt)] using h
  · intro hs u v _ _ hu hv hdu hdv
    exact common_diameter_calibration g L H a b ha hb hs u v hu hv (hdu.trans hdv.symm)

/-- Endpoint derivatives are necessary too: one-sided secants recover them. -/
theorem secants_iff_derivatives (g g' : ℝ → ℝ) (L H a b : ℝ)
    (hLH : L < H) (hg : ∀ x ∈ Icc L H, HasDerivAt g (g' x) x) :
    SecantBounds g L H a b ↔ ∀ x ∈ Icc L H, a ≤ g' x ∧ g' x ≤ b := by
  constructor
  · intro hs x hx
    have hlow : MonotoneOn (fun t => g t-a*t) (Icc L H) := by
      intro s hS t hT hst
      have h := (hs s t hS.1 hst hT.2).1
      nlinarith
    have hupp : MonotoneOn (fun t => b*t-g t) (Icc L H) := by
      intro s hS t hT hst
      have h := (hs s t hS.1 hst hT.2).2
      nlinarith
    have hd₁ : HasDerivAt (fun t => g t-a*t) (g' x-a) x := by
      simpa using (hg x hx).fun_sub ((hasDerivAt_id x).const_mul a)
    have hd₂ : HasDerivAt (fun t => b*t-g t) (b-g' x) x := by
      simpa using ((hasDerivAt_id x).const_mul b).fun_sub (hg x hx)
    have h₁ := hlow.derivWithin_nonneg (x := x)
    have h₂ := hupp.derivWithin_nonneg (x := x)
    rw [hd₁.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hLH x hx)] at h₁
    rw [hd₂.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hLH x hx)] at h₂
    constructor <;> linarith
  · intro h s t hLs hst htH
    have hcont : ContinuousOn g (Icc L H) := fun x hx => (hg x hx).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ g (interior (Icc L H)) :=
      fun x hx => (hg x (interior_subset hx)).differentiableAt.differentiableWithinAt
    constructor
    · apply (convex_Icc L H).mul_sub_le_image_sub_of_le_deriv hcont hdiff
        (fun x hx => by rw [(hg x (interior_subset hx)).deriv]; exact (h x (interior_subset hx)).1)
        s ⟨hLs, hst.trans htH⟩ t ⟨hLs.trans hst, htH⟩ hst
    · apply (convex_Icc L H).image_sub_le_mul_sub_of_deriv_le hcont hdiff
        (fun x hx => by rw [(hg x (interior_subset hx)).deriv]; exact (h x (interior_subset hx)).2)
        s ⟨hLs, hst.trans htH⟩ t ⟨hLs.trans hst, htH⟩ hst

end EvolutionaryDistortion
