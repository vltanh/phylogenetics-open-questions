module

public import CasterGTR.Covariance
public import Mathlib.Probability.Independence.Integration

/-!
# Independence of rate functions across populations

A population carries a random function of time. Its sigma algebra need
only be independent of those of other populations. A cut at a species
divergence separates the relevant families of sigma algebras.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Wastral Phylogenetics Caster Finset
open Real (exp exp_pos exp_add)

namespace CasterGTR.Calibration.Mixed

variable {X Ω : Type*} [Fintype X] [DecidableEq X] [mΩ : MeasurableSpace Ω]
  {ν : Measure Ω} {ρ : Ω → MSCRateField X} {m : Finset X → MeasurableSpace Ω}

/-- A family of mutually independent sigma algebras, one for each
population, with joint measurability in the local randomness and time. -/
structure Independent (ν : Measure Ω) (ρ : Ω → MSCRateField X)
    (m : Finset X → MeasurableSpace Ω) : Prop where
  sub : ∀ D, m D ≤ mΩ
  ind : iIndep m ν
  localMeasurable : ∀ D, Measurable[(m D).prod inferInstance] fun p : Ω × ℝ => ρ p.1 D p.2

omit [Fintype X] [DecidableEq X] in
theorem individual (hρ : IsRateLaw ν ρ) (ω : Ω) :
    IsRateLaw (Measure.dirac ()) (fun _ => ρ ω) where
  probability := inferInstance
  measurable D := (hρ.measurable D).comp (measurable_const.prodMk measurable_snd)
  pos _ := hρ.pos ω
  intervalIntegrable _ := hρ.intervalIntegrable ω

/-- Exponential attenuation between heights on the path above x. -/
def travel (σ : SpeciesTree X) (R : MSCRateField X) (k : ℝ) (x : X) (a b : ℝ) :=
  exp (-k * ∫ s in a..b, R (mscBranchAt σ {x} s) s)

/-- Two lineages enter a common population at age v. Their waiting
time has rate one. The truncation is immaterial under this law. -/
def continuation (σ : SpeciesTree X) (R : MSCRateField X) (k : ℝ) (x : X) (v : ℝ) :=
  ∫ t, travel σ R k x v (v + max t 0) ^ 2 ∂expMeasure 1

variable (σ : SpeciesTree X)

theorem travel_eq {R : MSCRateField X} (hR : IsRateLaw (Measure.dirac ()) (fun _ => R))
    (k : ℝ) (x : X) (a b : ℝ) :
    travel σ R k x a b = exp (-k * (height σ R x b - height σ R x a)) := by
  rw [height_sub σ hR]
  rfl

theorem travel_add {R : MSCRateField X} (hR : IsRateLaw (Measure.dirac ()) (fun _ => R))
    (k : ℝ) (x : X) (a b c : ℝ) :
    travel σ R k x a c = travel σ R k x a b * travel σ R k x b c := by
  simp only [travel_eq σ hR, ← exp_add]
  congr 1
  ring

theorem travel_le {R : MSCRateField X} (hR : IsRateLaw (Measure.dirac ()) (fun _ => R))
    {k : ℝ} (hk : 0 ≤ k) (x : X) {a b : ℝ} (hab : a ≤ b) : travel σ R k x a b ≤ 1 := by
  rw [travel_eq σ hR, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk)
    (sub_nonneg.mpr ((height_strictMono σ hR x).monotone hab))

abbrev group (m : Finset X → MeasurableSpace Ω) (S : Set (Finset X)) :=
  ⨆ D ∈ S, m D

omit [Fintype X] [DecidableEq X] in
theorem group_le (hi : Independent ν ρ m) (S : Set (Finset X)) : group m S ≤ mΩ :=
  iSup₂_le fun D _ => hi.sub D

omit [Fintype X] [DecidableEq X] in
theorem split_mean (hi : Independent ν ρ m) {S T : Set (Finset X)} (hst : Disjoint S T)
    {f g : Ω → ℝ} (hf : Measurable[group m S] f) (hg : Measurable[group m T] g) :
    (∫ ω, f ω * g ω ∂ν) = (∫ ω, f ω ∂ν) * ∫ ω, g ω ∂ν := by
  have he : IndepFun f g ν :=
    indep_of_indep_of_le (indep_iSup_of_disjoint hi.sub hi.ind hst) hf.comap_le hg.comap_le
  exact he.integral_mul_eq_mul_integral (hf.mono (group_le hi S) le_rfl).aestronglyMeasurable
    (hg.mono (group_le hi T) le_rfl).aestronglyMeasurable

/-- Retain only the populations in S in a measurable path integral.
The upper endpoint of a branch has zero integration mass. -/
private theorem restricted_path (hi : Independent ν ρ m) {S : Set (Finset X)}
    (k : ℝ) (x : X) (a : ℝ) (b : ℝ → ℝ) (hb : Measurable b) (hab : ∀ t, a ≤ b t)
    (hp : ∀ t s, a ≤ s → s < b t → mscBranchAt σ {x} s ∈ S) :
    Measurable[(group m S).prod inferInstance]
      (fun p : Ω × ℝ => travel σ (ρ p.1) k x a (b p.2)) := by
  classical
  let R : Ω → MSCRateField X := fun ω D t => if D ∈ S then ρ ω D t else 0
  have hr (D : Finset X) :
      Measurable[(group m S).prod inferInstance] (fun p : Ω × ℝ => R p.1 D p.2) := by
    by_cases h : D ∈ S
    · simp only [R, h, ↓reduceIte]
      exact (hi.localMeasurable D).mono (MeasurableSpace.prod_mono (le_iSup₂ (f := fun D (_ : D ∈ S) => m D) D h) le_rfl) le_rfl
    · simp only [R, h, ↓reduceIte]
      exact measurable_const
  have he : (fun p : Ω × ℝ => travel σ (ρ p.1) k x a (b p.2)) =
      fun p => travel σ (R p.1) k x a (b p.2) := by
    funext p
    unfold travel
    congr 2
    refine intervalIntegral.integral_congr_ae ?_
    have hn : ∀ᵐ s : ℝ, s ≠ b p.2 := by simp [ae_iff]
    filter_upwards [hn] with s hs
    rw [Set.uIoc_of_le (hab p.2)]
    intro h
    exact (ite_eq_left (hp p.2 s h.1.le (lt_of_le_of_ne h.2 hs))).symm
  rw [he]
  let _ : MeasurableSpace Ω := group m S
  have hmeas := measurable_rate_mscBranchAt σ {x} (ρ := R) hr
  have hm := measurable_intervalIntegral_prod (measurable_const (a := a)) hb
    (g := fun ω t => R ω (mscBranchAt σ {x} t) t) hmeas
  exact (measurable_const.mul (hm.comp measurable_swap)).exp

def before (x y : X) : Set (Finset X) := {D | x ∈ D ∧ y ∉ D}
def above (x y : X) : Set (Finset X) := {D | x ∈ D ∧ y ∈ D}

theorem tip_le (x y : X) : speciesHeight σ {x} ≤ speciesHeight σ {x,y} :=
  speciesHeight_mono σ (by simp)

theorem root_ge (x y : X) : speciesHeight σ {x,y} ≤ speciesHeight σ univ :=
  speciesHeight_mono σ (subset_univ _)

theorem in_before {x y : X} {s : ℝ} (hs : speciesHeight σ {x} ≤ s)
    (ht : s < speciesHeight σ {x,y}) : mscBranchAt σ {x} s ∈ before x y := by
  obtain ⟨_,h,h',_⟩ := mscBranchAt_spec σ (singleton_nonempty x) (σ.singleton_mem x)
    Subset.rfl hs
  have hx := singleton_subset_iff.mp h
  exact ⟨hx, fun hy => ht.not_ge ((speciesHeight_mono σ
    (insert_subset hx (singleton_subset_iff.mpr hy))).trans h')⟩

theorem in_above {x y : X} {s : ℝ} (hs : speciesHeight σ {x,y} ≤ s) :
    mscBranchAt σ {x} s ∈ above x y := by
  have hm (a b : X) (h : speciesHeight σ {a,b} ≤ s) : a ∈ mscBranchAt σ {a} s :=
    singleton_subset_iff.mp (mscBranchAt_spec σ (singleton_nonempty a) (σ.singleton_mem a)
      Subset.rfl ((tip_le σ a b).trans h)).2.1
  exact ⟨hm x y hs, by rw [branch_eq σ x y hs]; exact hm y x (by rwa [pair_comm])⟩

theorem before_measurable (hi : Independent ν ρ m) (k : ℝ) (x y : X)
    {a : ℝ} (ha : speciesHeight σ {x} ≤ a) (hb : a ≤ speciesHeight σ {x,y}) :
    Measurable[group m (before x y)] (fun ω => travel σ (ρ ω) k x a (speciesHeight σ {x,y})) := by
  have h := restricted_path σ hi (S := before x y) k x a (fun _ => speciesHeight σ {x,y})
    measurable_const (fun _ => hb) (fun _ _ hs ht => in_before σ (ha.trans hs) ht)
  let _ : MeasurableSpace Ω := group m (before x y)
  exact h.comp (measurable_id.prodMk (measurable_const (a := (0 : ℝ))))

theorem above_measurable (hi : Independent ν ρ m) (k : ℝ) (x y : X) :
    Measurable[group m (above x y)] (fun ω =>
      travel σ (ρ ω) k x (speciesHeight σ {x,y}) (speciesHeight σ univ)) := by
  have h := restricted_path σ hi (S := above x y) k x (speciesHeight σ {x,y})
    (fun _ => speciesHeight σ univ) measurable_const (fun _ => root_ge σ x y)
    (fun _ _ hs _ => in_above σ hs)
  let _ : MeasurableSpace Ω := group m (above x y)
  exact h.comp (measurable_id.prodMk (measurable_const (a := (0 : ℝ))))

theorem continuation_measurable (hi : Independent ν ρ m) (k : ℝ) (x y : X) :
    Measurable[group m (above x y)] (fun ω =>
      continuation σ (ρ ω) k x (speciesHeight σ {x,y})) := by
  let v := speciesHeight σ {x,y}
  have h := restricted_path σ hi (S := above x y) k x v (fun t => v + max t 0)
    (by fun_prop) (fun _ => le_add_of_nonneg_right (le_max_right _ _))
    (fun _ _ hs _ => in_above σ hs)
  let _ : MeasurableSpace Ω := group m (above x y)
  exact ((h.pow_const 2).stronglyMeasurable.integral_prod_right' (ν := expMeasure 1)).measurable

end CasterGTR.Calibration.Mixed
