module

public import RateMoment.Mixtures

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace RateMoment

open MeasureTheory Set Filter Topology

variable {μ ν : Measure ℝ} {d : ℕ} {fin : Bool} {u t : ℝ}

theorem dirac_of_ae_eq [IsProbabilityMeasure μ] {a : ℝ} (h : ∀ᵐ x ∂μ, x = a) :
    μ = Measure.dirac a := by
  have he := Measure.map_congr (mβ := inferInstanceAs (MeasurableSpace ℝ))
    (show (id : ℝ → ℝ) =ᵐ[μ] (fun _ => a) from h)
  simpa [Measure.map_const] using he

theorem constant_of_second_moment [IsProbabilityMeasure μ] {f : ℝ → ℝ} (hf : Integrable f μ)
    (h2 : Integrable (fun x => f x ^ 2) μ)
    (hle : (∫ x, f x ^ 2 ∂μ) ≤ (∫ x, f x ∂μ) ^ 2) :
    ∀ᵐ x ∂μ, f x = ∫ y, f y ∂μ := by
  let c := ∫ x, f x ∂μ
  let g := fun x => f x ^ 2 - (2*c)*f x + c^2
  have he (x : ℝ) : g x = (f x-c)^2 := by unfold g; ring
  have hn : 0 ≤ᵐ[μ] g := Eventually.of_forall fun x => by
    change 0 ≤ g x
    rw [he]
    exact sq_nonneg _
  have hi : Integrable (fun x => f x ^ 2 - (2*c)*f x) μ := h2.sub (hf.const_mul (2*c))
  have hg : Integrable g μ := hi.add (integrable_const (c^2))
  have hzero : (∫ x, g x ∂μ) = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae hn)
    unfold g
    rw [integral_add hi (integrable_const _),integral_sub h2 (hf.const_mul _),
      integral_const_mul,integral_const]
    simp only [probReal_univ,one_smul]
    unfold c
    linarith
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn hg).mp hzero
  filter_upwards [hz] with x hx
  change g x = 0 at hx
  rw [he,sq_eq_zero_iff,sub_eq_zero] at hx
  exact hx

/-- `prop:atom` A unit cap forces the common rate to be one. -/
theorem cap_one_dirac (hμ : μ ∈ lawClass d fin (some 1)) : μ = Measure.dirac 1 := by
  obtain ⟨hm,h1,h2⟩ := hμ.2.2 1 rfl
  let := hm.1
  have hmean : (∫ x, x ∂μ) = 1 := by simpa [lawMoment] using h1
  have hf : Integrable (fun x => x) μ := by simpa using hm.2.2 1 (by decide)
  apply dirac_of_ae_eq
  rw [← hmean]
  apply constant_of_second_moment hf (hm.2.2 2 le_rfl)
  rw [hmean,one_pow]
  exact h2

/-- `prop:atom` The second transform contrast detects exactly the point masses. -/
theorem point_mass_iff (hμ : admissible d μ) (hu : 0 < u) :
    lawLaplace μ (2*u) = lawLaplace μ u ^ 2 ↔
      ∃ a : ℝ, 0 < a ∧ μ = Measure.dirac a := by
  have hm (x : ℝ) : Real.exp (-(2*u)*x) = Real.exp (-u*x)^2 := by
    rw [show -(2*u)*x = -u*x + -u*x by ring, Real.exp_add,sq]
  constructor
  · intro h
    let := hμ.1
    have hi := integrable_transform hμ (by positivity : 0 ≤ 2*u)
    unfold lawLaplace at h
    simp only [hm] at hi h
    have hc := constant_of_second_moment (integrable_transform hμ hu.le) hi h.le
    obtain ⟨a,ha,he⟩ := (hμ.2.1.and hc).exists
    refine ⟨a,ha,dirac_of_ae_eq ?_⟩
    filter_upwards [hc] with x hx
    exact mul_left_cancel₀ (neg_ne_zero.mpr hu.ne') (Real.exp_injective (hx.trans he.symm))
  · rintro ⟨a,_,rfl⟩
    simp only [lawLaplace,integral_dirac,hm]

/-- `prop:atom` At a point mass the joint table determines both parameters. -/
theorem point_mass_recovery {a : ℝ} (hμ : admissible d μ) (hν : admissible d ν)
    (hu : 2 < u) (ht : 2 < t) (ha : μ = Measure.dirac a)
    (h : lawTripod μ u = lawTripod ν t) : μ = ν ∧ u = t := by
  have eq := (law_tripod_iff hμ hν hu ht).mp h
  have eq4 : lawLaplace μ 4 = lawLaplace ν 4 := eq 0
  have eq1 : lawLaplace μ u = lawLaplace ν t := eq 1
  have eq2 : lawLaplace μ (2*u) = lawLaplace ν (2*t) := eq 2
  have hp : 0 < a := by
    have h0 := hμ.2.1
    rwa [ha,ae_dirac_eq] at h0
  have hd : lawLaplace ν (2*t) = lawLaplace ν t ^ 2 := by
    rw [← eq1,← eq2]
    exact (point_mass_iff hμ (by linarith : 0 < u)).mpr ⟨a,hp,ha⟩
  obtain ⟨b,_,hb⟩ := (point_mass_iff hν (by linarith : 0 < t)).mp hd
  have he : μ = ν := by
    simp only [ha,hb,lawLaplace,integral_dirac,Real.exp_eq_exp] at eq4
    rw [ha,hb,show a = b by linarith]
  rw [← he] at eq1
  exact ⟨he,(law_laplace_strict hμ).injOn (by show 0 ≤ u; linarith)
    (by show 0 ≤ t; linarith) eq1⟩

end RateMoment
