module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Tactic

@[expose] public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace LengthPriors

variable {G X : Type*} [Group G] [Fintype G] [MulAction G X]

/-- The selector contains exactly one point of every orbit. -/
def Selector (G : Type*) [Group G] [MulAction G X] (D : Set X) : Prop :=
  ∀ x : X, ∃! y, y ∈ MulAction.orbit G x ∧ y ∈ D

noncomputable def stabilizerSize (G : Type*) [Group G] [Fintype G] [MulAction G X]
    (x : X) : ℝ≥0∞ := by
  classical
  exact ∑ g : G, if g • x = x then 1 else 0

theorem stabilizerSize_eq (x : X) :
    stabilizerSize G x = (Nat.card (MulAction.stabilizer G x) : ℝ≥0∞) := by
  classical
  let : Fintype (MulAction.stabilizer G x) := Fintype.ofFinite _
  simp [stabilizerSize, Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype,
    MulAction.mem_stabilizer_iff]

theorem stabilizer_times_orbit (x : X) :
    stabilizerSize G x * (Nat.card (MulAction.orbit G x) : ℝ≥0∞) = Fintype.card G := by
  classical
  let : Finite (MulAction.orbit G x) := Set.finite_range (fun g : G => g • x)
  let : Fintype (MulAction.orbit G x) := Fintype.ofFinite _
  let : Fintype (MulAction.stabilizer G x) := Fintype.ofFinite _
  rw [stabilizerSize_eq, mul_comm]
  exact_mod_cast (by simpa [Nat.card_eq_fintype_card] using
    MulAction.card_orbit_mul_card_stabilizer_eq_card_group G x :
      Nat.card (MulAction.orbit G x) * Nat.card (MulAction.stabilizer G x) = Fintype.card G)

theorem hits_selector {D : Set X} (hd : Selector G D) (x : X) :
    ∑ g : G, D.indicator (fun _ => (1:ℝ≥0∞)) (g • x) = stabilizerSize G x := by
  classical
  obtain ⟨y, ⟨⟨h, rfl⟩, hy⟩, unique⟩ := hd x
  symm
  apply Fintype.sum_equiv (Equiv.mulLeft h)
  intro a
  have iff : (h * a) • x ∈ D ↔ a • x = x := by
    constructor
    · intro hmem
      have eq := unique ((h*a) • x) ⟨⟨h*a, rfl⟩, hmem⟩
      simpa [mul_smul] using congrArg (h⁻¹ • ·) eq
    · intro he
      simpa [mul_smul, he] using hy
  change (if a • x = x then 1 else 0) = D.indicator (fun _ => 1) ((h*a) • x)
  simp only [Set.indicator_apply, iff]

variable [MeasurableSpace X] (μ : Measure X)

/-- The finite-action change of measure, valid for atomic and continuous base measures. -/
theorem integrate_selector {D : Set X} (selects : Selector G D) (hD : MeasurableSet D)
    (preserves : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    (f : X → ℝ≥0∞) (hf : Measurable f) (inv : ∀ g : G, ∀ x, f (g • x) = f x) :
    ∫⁻ x, stabilizerSize G x * f x ∂μ = Fintype.card G * ∫⁻ x in D, f x ∂μ := by
  classical
  have point : ∀ x, stabilizerSize G x * f x = ∑ g : G, D.indicator f (g • x) := by
    intro x
    rw [← hits_selector selects, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro g _
    by_cases h : g • x ∈ D <;> simp [h, inv g x]
  simp_rw [point]
  rw [lintegral_finsetSum (f := fun g x => D.indicator f (g • x)) Finset.univ
    (fun g _ => (hf.indicator hD).comp (preserves g).measurable)]
  simp_rw [fun g => (preserves g).lintegral_comp (hf.indicator hD)]
  simp [lintegral_indicator hD]

/-- Weighted Burnside formula for an arbitrary invariant measure. -/
theorem burnside_measure {D : Set X} (selects : Selector G D) (hD : MeasurableSet D)
    (preserves : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    (hfix : ∀ g : G, MeasurableSet {x : X | g • x = x}) :
    ∑ g : G, μ {x : X | g • x = x} = Fintype.card G * μ D := by
  classical
  have main := integrate_selector μ selects hD preserves (fun _ => 1) measurable_const
    (fun _ _ => rfl)
  simp only [mul_one, lintegral_const, Measure.restrict_apply_univ, one_mul] at main
  rw [← main]
  calc
    _ = ∑ g : G, ∫⁻ x, ({x : X | g • x = x} : Set X).indicator (fun _ => 1) x ∂μ := by
      simp [hfix]
    _ = _ := by
      rw [← lintegral_finsetSum _ (fun g _ => measurable_const.indicator (hfix g))]
      simp [stabilizerSize, Set.indicator_apply]

theorem free_volume {D : Set X} (selects : Selector G D) (hD : MeasurableSet D)
    (preserves : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    (free : ∀ᵐ x ∂μ, stabilizerSize G x = 1) :
    μ Set.univ = Fintype.card G * μ D := by
  have main := integrate_selector μ selects hD preserves (fun _ => 1) measurable_const
    (fun _ _ => rfl)
  simp only [mul_one, lintegral_const, Measure.restrict_apply_univ, one_mul] at main
  rw [lintegral_congr_ae free] at main
  simpa using main

/-- Equality of the measures on any measurable orbit encoding. -/
theorem push_selector {Y : Type*} [MeasurableSpace Y] {D : Set X}
    (selects : Selector G D) (hD : MeasurableSet D)
    (preserves : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    (q : X → Y) (hq : Measurable q) (inv : ∀ g : G, ∀ x, q (g • x) = q x) :
    (μ.withDensity (stabilizerSize G)).map q =
       (Fintype.card G : ℝ≥0∞) • (μ.restrict D).map q := by
  classical
  ext A hA
  rw [Measure.map_apply hq hA, withDensity_apply _ (hq hA), smul_apply,
    Measure.map_apply hq hA]
  have main := integrate_selector μ selects hD preserves (A.indicator (fun _ => (1:ℝ≥0∞)) ∘ q)
    ((measurable_const.indicator hA).comp hq) (fun g x => by simp [inv g x])
  have eq : (fun x => stabilizerSize G x * (A.indicator (fun _ => 1) ∘ q) x) =
      (q ⁻¹' A).indicator (stabilizerSize G) := by
    funext x
    by_cases hx : q x ∈ A <;> simp [hx]
  rw [eq, lintegral_indicator (hq hA)] at main
  have sig : (∫⁻ x in D, (A.indicator (fun _ => (1:ℝ≥0∞)) ∘ q) x ∂μ) = (μ.restrict D) (q ⁻¹' A) := by
    change (∫⁻ x, (q ⁻¹' A).indicator (fun _ => 1) x ∂(μ.restrict D)) = _
    simp [lintegral_indicator_const (hq hA)]
  rw [sig] at main
  exact main

/-- On C fully labelled copies, the s(x)/(C*|G|) density integrates any
    invariant nonnegative test function to exactly one selector integral. -/
theorem labelled_copy_lift {D : Set X} (selects : Selector G D) (hD : MeasurableSet D)
    (preserves : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    (C : ℕ) (pos : C ≠ 0) (f : X → ℝ≥0∞) (hf : Measurable f)
    (inv : ∀ g : G, ∀ x, f (g • x) = f x) :
    (C : ℝ≥0∞) * ∫⁻ x, ((C : ℝ≥0∞) * (Fintype.card G : ℝ≥0∞))⁻¹ *
      (stabilizerSize G x * f x) ∂μ = ∫⁻ x in D, f x ∂μ := by
  have cg : (Fintype.card G : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have cc : (C : ℝ≥0∞) ≠ 0 := by exact_mod_cast pos
  rw [lintegral_const_mul' _ _ (by simp [cc,cg]), integrate_selector μ selects hD preserves f hf inv]
  calc
    _ = (((C : ℝ≥0∞) * (Fintype.card G : ℝ≥0∞)) *
      ((C : ℝ≥0∞) * (Fintype.card G : ℝ≥0∞))⁻¹) * ∫⁻ x in D, f x ∂μ := by ac_rfl
    _ = _ := by rw [ENNReal.mul_inv_cancel (by simp [cc, cg]) (by finiteness), one_mul]

end LengthPriors
