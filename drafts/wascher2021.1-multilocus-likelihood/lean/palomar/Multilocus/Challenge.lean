import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.NormNum

-- BEGIN SHARED DEFINITIONS
namespace Multilocus

open scoped Classical

open scoped BigOperators

@[ext] structure Law (A : Type*) [Fintype A] where
  mass : A → ℝ
  nonneg : ∀ a, 0 ≤ mass a
  total : ∑ a, mass a = 1

noncomputable def affinity {A : Type*} [Fintype A] (p q : Law A) : ℝ :=
  ∑ a, Real.sqrt (p.mass a) * Real.sqrt (q.mass a)

noncomputable def l1 {A : Type*} [Fintype A] (p q : Law A) : ℝ :=
  ∑ a, |p.mass a - q.mass a|

noncomputable def eventMass {A : Type*} [Fintype A] (p : Law A) (E : A → Prop) : ℝ :=
  ∑ a, if E a then p.mass a else 0

noncomputable def pushLaw {A B : Type*} [Fintype A] [Fintype B]
    (p : Law A) (f : A → B) : Law B := by
  classical
  exact {
    mass := fun b => ∑ a ∈ Finset.univ.filter (fun a => f a = b), p.mass a
    nonneg := fun b => Finset.sum_nonneg (fun a _ => p.nonneg a)
    total := by simpa using (Finset.sum_fiberwise Finset.univ f p.mass).trans p.total }

noncomputable def productLaw {I : Type*} [Fintype I] [DecidableEq I] {A : I → Type*}
    [∀ i, Fintype (A i)] (p : ∀ i, Law (A i)) : Law (∀ i, A i) := by
  classical
  exact {
    mass := fun x => ∏ i, (p i).mass (x i)
    nonneg := fun x => Finset.prod_nonneg (fun i _ => (p i).nonneg (x i))
    total := by
      have h := Finset.prod_univ_sum (fun i => (Finset.univ : Finset (A i)))
        (fun i a => (p i).mass a)
      simpa only [Fintype.piFinset_univ, Law.total,
        Finset.prod_const_one] using h.symm }

noncomputable def sampleLaw {A : Type*} [Fintype A] (p : Law A) (n : ℕ) :
    Law (Fin n → A) := productLaw (fun _ : Fin n => p)

abbrev Data (J : Type*) (A : J → Type*) (n : J → ℕ) := ∀ j, Fin (n j) → A j

abbrev Code (J : Type*) (A : J → Type*) (n : J → ℕ) := ∀ j, A j → Fin (n j + 1)

noncomputable def dataLaw {J : Type*} [Fintype J] {A : J → Type*}
    [∀ j, Fintype (A j)] (p : ∀ j, Law (A j)) (n : J → ℕ) : Law (Data J A n) :=
  productLaw (fun j => sampleLaw (p j) (n j))

noncomputable def typeCode {J : Type*} [Fintype J] {A : J → Type*}
    [∀ j, Fintype (A j)] (n : J → ℕ) (x : Data J A n) : Code J A n := by
  classical
  exact fun j a => ⟨(Finset.univ.filter (fun i => x j i = a)).card, by
    have h := Finset.card_le_card (Finset.filter_subset
      (fun i => x j i = a) (Finset.univ : Finset (Fin (n j))))
    simpa using Nat.lt_succ_of_le h⟩

noncomputable def typeCount {J : Type*} [Fintype J] (A : J → Type*)
    [∀ j, Fintype (A j)] (n : J → ℕ) : ℕ :=
  ∏ j, (n j + 1) ^ Fintype.card (A j)

noncomputable def misleading {J Θ : Type*} [Fintype J] {A : J → Type*}
    [∀ j, Fintype (A j)] (p : ∀ j, Law (A j))
    (q : Θ → ∀ j, Law (A j)) (bad : Θ → Prop) (n : J → ℕ)
    (a : ℝ) (x : Data J A n) : Prop :=
  ∃ θ, bad θ ∧ a ^ 2 * (dataLaw p n).mass x ≤ (dataLaw (q θ) n).mass x

abbrev Block (A : Type*) (m : ℕ) := A × (Fin m → A)

noncomputable def blockConditional {A : Type*} [Fintype A]
    (p : Law A) (m : ℕ) (x : Block A m) : ℝ :=
  p.mass x.1 * ∏ i, p.mass (x.2 i)

noncomputable def locusProb {G A : Type*} [MeasurableSpace G] [Fintype A]
    (μ : MeasureTheory.Measure G) (k : G → Law A) (m : ℕ) (x : Block A m) : ℝ :=
  ∫ g, blockConditional (k g) m x ∂μ

noncomputable def eventMatrix {A I : Type*} [Fintype A] [Fintype I]
    (p : Law A) (events : I → I → Finset A) : Matrix I I ℝ :=
  fun i j => ∑ a ∈ events i j, p.mass a

noncomputable def detConstant (I : Type*) [Fintype I] : ℝ :=
  (Fintype.card I : ℝ) * (Fintype.card I).factorial

open MeasureTheory

theorem mass_le_one {A : Type*} [Fintype A] (p : Law A) (a : A) : p.mass a ≤ 1 := by
  rw [← p.total]
  exact Finset.single_le_sum (fun b _ => p.nonneg b) (Finset.mem_univ a)

variable {G A : Type*} [MeasurableSpace G] [Fintype A]

theorem conditional_nonneg (p : Law A) (m : ℕ) (x : Block A m) :
    0 ≤ blockConditional p m x :=
  mul_nonneg (p.nonneg _) (Finset.prod_nonneg (fun _ _ => p.nonneg _))

theorem conditional_le_one (p : Law A) (m : ℕ) (x : Block A m) :
    blockConditional p m x ≤ 1 := by
  have htail : (∏ i, p.mass (x.2 i)) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => p.nonneg _) (fun _ _ => mass_le_one p _)
  exact (mul_le_mul (mass_le_one p _) htail
    (Finset.prod_nonneg (fun _ _ => p.nonneg _)) (by norm_num)).trans (by norm_num)

theorem conditional_marginal (p : Law A) (m : ℕ) (a : A) :
    (∑ y : Fin m → A, blockConditional p m (a,y)) = p.mass a := by
  change (∑ y : Fin m → A, p.mass a * ∏ i, p.mass (y i)) = p.mass a
  rw [← Finset.mul_sum]
  have h := (sampleLaw p m).total
  change (∑ y : Fin m → A, ∏ i, p.mass (y i)) = 1 at h
  rw [h, mul_one]

theorem conditional_total (p : Law A) (m : ℕ) :
    (∑ x : Block A m, blockConditional p m x) = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [conditional_marginal]
  exact p.total

theorem conditional_integrable (μ : Measure G) [IsProbabilityMeasure μ]
    (k : G → Law A) (hm : ∀ a, AEStronglyMeasurable (fun g => (k g).mass a) μ)
    (m : ℕ) (x : Block A m) : Integrable (fun g => blockConditional (k g) m x) μ := by
  apply (integrable_const (1 : ℝ)).mono'
  · exact (hm x.1).mul (Finset.aestronglyMeasurable_fun_prod _ (fun i _ => hm (x.2 i)))
  · apply Filter.Eventually.of_forall
    intro g
    rw [Real.norm_eq_abs, abs_of_nonneg (conditional_nonneg _ _ _)]
    exact conditional_le_one _ _ _


noncomputable def integratedLaw (μ : Measure G) [IsProbabilityMeasure μ]
    (k : G → Law A) (hm : ∀ a, AEStronglyMeasurable (fun g => (k g).mass a) μ)
    (m : ℕ) : Law (Block A m) where
  mass := locusProb μ k m
  nonneg x := integral_nonneg (fun g => conditional_nonneg _ _ _)
  total := by
    unfold locusProb
    rw [← integral_finsetSum Finset.univ (fun x _ => conditional_integrable μ k hm m x)]
    simp_rw [conditional_total]
    simp

noncomputable def siteLaw (μ : Measure G) [IsProbabilityMeasure μ]
    (k : G → Law A) (hm : ∀ a, AEStronglyMeasurable (fun g => (k g).mass a) μ) : Law A :=
  pushLaw (integratedLaw μ k hm 0) Prod.fst

/-- Ordinary four-state JC transition at a specified eigenvalue retention. -/
noncomputable def jcTransition (u : ℝ) (i j : Fin 4) : ℝ :=
  if i = j then (1 + 3 * u) / 4 else (1 - u) / 4

/-- The pairwise JC eigencontrast integrated over an exponential coalescent wait. -/
noncomputable def jcPairLaplace (c s : ℝ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), c * Real.exp (-c * u) * Real.exp (-2 * (s + u))

noncomputable def jcAgreement (c s : ℝ) : ℝ := 1 / 4 + 3 / 4 * jcPairLaplace c s


end Multilocus
-- END SHARED DEFINITIONS

namespace MultilocusChallenge
open Multilocus MeasureTheory Set
open scoped BigOperators
open scoped Classical
variable {A B G : Type*} [Fintype A] [Fintype B] [MeasurableSpace G]

theorem l1_affinity (p q : Law A) : l1 p q ^ 2 ≤ 8 * (1 - affinity p q) := by
  sorry

theorem l1_push_le (p q : Law A) (f : A → B) : l1 (pushLaw p f) (pushLaw q f) ≤ l1 p q := by
  sorry

theorem finite_code_bound {X C Θ : Type*} [Fintype X] [Fintype C]
    (p : Law X) (q : Θ → Law X) (bad : Θ → Prop) (code : X → C)
    (hp : ∀ x y, code x = code y → p.mass x = p.mass y)
    (hq : ∀ θ x y, code x = code y → (q θ).mass x = (q θ).mass y)
    (a R : ℝ) (ha : 0 ≤ a) (hR : 0 ≤ R)
    (hsep : ∀ θ, bad θ → affinity p (q θ) ≤ R) :
    a * eventMass p (fun x => ∃ θ, bad θ ∧ a ^ 2 * p.mass x ≤ (q θ).mass x)
      ≤ Fintype.card C * R := by
  sorry

theorem mass_eq_of_typeCode_eq {J : Type*} [Fintype J] {A : J → Type*}
    [∀ j, Fintype (A j)] (p : ∀ j, Law (A j)) (n : J → ℕ)
    (x y : Data J A n) (h : typeCode n x = typeCode n y) :
    (dataLaw p n).mass x = (dataLaw p n).mass y := by
  sorry

theorem card_code {J : Type*} [Fintype J] (A : J → Type*)
    [∀ j, Fintype (A j)] (n : J → ℕ) :
    Fintype.card (Code J A n) = typeCount A n := by
  sorry

theorem affinity_data {J : Type*} [Fintype J] {A : J → Type*}
    [∀ j, Fintype (A j)] (p q : ∀ j, Law (A j)) (n : J → ℕ) :
    affinity (dataLaw p n) (dataLaw q n) = ∏ j, affinity (p j) (q j) ^ n j := by
  sorry

theorem multilocus_affinity_bound {J Θ : Type*} [Fintype J] {A : J → Type*}
    [∀ j, Fintype (A j)] (p : ∀ j, Law (A j))
    (q : Θ → ∀ j, Law (A j)) (bad : Θ → Prop) (n : J → ℕ)
    (a R : ℝ) (ha : 0 < a) (hR : 0 ≤ R)
    (hsep : ∀ θ, bad θ → (∏ j, affinity (p j) (q θ j) ^ n j) ≤ R) :
    eventMass (dataLaw p n) (misleading p q bad n a) ≤ (typeCount A n : ℝ) * R / a := by
  sorry

theorem multilocus_marginal_bound {J Θ B : Type*} [Fintype J] [Fintype B]
    {A : J → Type*} [∀ j, Fintype (A j)] (p : ∀ j, Law (A j))
    (q : Θ → ∀ j, Law (A j)) (bad : Θ → Prop) (f : ∀ j, A j → B)
    (n : J → ℕ) (a δ : ℝ) (ha : 0 < a) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 2)
    (hgap : ∀ θ, bad θ → ∀ j, δ ≤ l1 (pushLaw (p j) (f j)) (pushLaw (q θ j) (f j))) :
    eventMass (dataLaw p n) (misleading p q bad n a) ≤
      (typeCount A n : ℝ) * (1 - δ ^ 2 / 8) ^ (∑ j, n j) / a := by
  sorry

theorem typeCount_le_polynomial {J : Type*} [Fintype J] (A : J → Type*)
    [∀ j, Fintype (A j)] (n : J → ℕ) :
    typeCount A n ≤ ((∑ j, n j) + 1) ^ (∑ j, Fintype.card (A j)) := by
  sorry

theorem polynomial_geometric_limit (d : ℕ) {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ d * r ^ n) Filter.atTop (nhds 0) := by
  sorry

theorem integrated_first_site (μ : Measure G) [IsProbabilityMeasure μ]
    (k : G → Law A) (hm : ∀ a, AEStronglyMeasurable (fun g => (k g).mass a) μ)
    (m : ℕ) (a : A) :
    (∑ y : Fin m → A, locusProb μ k m (a,y)) = ∫ g, (k g).mass a ∂μ := by
  sorry

theorem integrated_push_first (μ : Measure G) [IsProbabilityMeasure μ]
    (k : G → Law A) (hm : ∀ a, AEStronglyMeasurable (fun g => (k g).mass a) μ)
    (m : ℕ) : pushLaw (integratedLaw μ k hm m) Prod.fst = siteLaw μ k hm := by
  sorry

theorem det_lipschitz {I : Type*} [Fintype I] [DecidableEq I]
    (M N : Matrix I I ℝ) (d : ℝ)
    (hM : ∀ i j, |M i j| ≤ 1) (hN : ∀ i j, |N i j| ≤ 1)
    (hMN : ∀ i j, |M i j - N i j| ≤ d) :
    |M.det - N.det| ≤ detConstant I * d := by
  sorry

theorem determinant_gap {A I : Type*} [Fintype A] [Fintype I] [DecidableEq I]
    (p q : Law A) (events : I → I → Finset A) {δ : ℝ}
    (hc : 0 < detConstant I) (hd : δ * detConstant I ≤ |(eventMatrix p events).det|)
    (hq : (eventMatrix q events).rank < Fintype.card I) : δ ≤ l1 p q := by
  sorry

theorem symmetry_separation {A : Type*} [Fintype A]
    (p q : Law A) (s t : Finset A)
    (hq : (∑ a ∈ s, q.mass a) = ∑ a ∈ t, q.mass a) :
    |(∑ a ∈ s, p.mass a) - ∑ a ∈ t, p.mass a| ≤ l1 p q := by
  sorry

theorem symmetry_determinant_separation {A I : Type*} [Fintype A] [Fintype I] [DecidableEq I]
    (p q : Law A) (events₁ events₂ : I → I → Finset A)
    (hq : eventMatrix q events₁ = eventMatrix q events₂) :
    |(eventMatrix p events₁).det - (eventMatrix p events₂).det| ≤ detConstant I * l1 p q := by
  sorry

theorem symmetry_determinant_gap {A I : Type*} [Fintype A] [Fintype I] [DecidableEq I]
    (p q : Law A) (events₁ events₂ : I → I → Finset A) {δ : ℝ}
    (hc : 0 < detConstant I)
    (hd : δ * detConstant I ≤ |(eventMatrix p events₁).det - (eventMatrix p events₂).det|)
    (hq : eventMatrix q events₁ = eventMatrix q events₂) : δ ≤ l1 p q := by
  sorry

theorem jc_pair_pruning (a b : ℝ) (i : Fin 4) :
    (∑ j, jcTransition a i j * jcTransition b i j) = 1 / 4 + 3 / 4 * (a * b) := by
  sorry

theorem jc_pair_laplace {c : ℝ} (hc : 0 < c) (s : ℝ) :
    jcPairLaplace c s = c / (c + 2) * Real.exp (-2 * s) := by
  sorry

theorem jc_agreement_integral {c : ℝ} (hc : 0 < c) (s : ℝ) (i : Fin 4) :
    (∫ u in Ioi (0 : ℝ), c * Real.exp (-c * u) *
      ∑ j, jcTransition (Real.exp (-(s + u))) i j *
        jcTransition (Real.exp (-(s + u))) i j) = jcAgreement c s := by
  sorry

theorem jc_agreement_gap {c : ℝ} (hc : 0 < c) (s t : ℝ) :
    jcAgreement c s - jcAgreement c t =
      3 * c / (4 * (c + 2)) * (Real.exp (-2 * s) - Real.exp (-2 * t)) := by
  sorry

theorem jc_agreement_gap_pos {c s t : ℝ} (hc : 0 < c) (hst : s < t) :
    0 < jcAgreement c s - jcAgreement c t := by
  sorry

theorem uniform_rank_gap {A I T Θ : Type*} [Fintype A] [Fintype I] [DecidableEq I]
    [Fintype T] [Nonempty T] (p : Law A) (q : Θ → Law A) (which : Θ → T)
    (events : T → I → I → Finset A) (hc : 0 < detConstant I)
    (hp : ∀ t, (eventMatrix p (events t)).det ≠ 0)
    (hq : ∀ θ, (eventMatrix (q θ) (events (which θ))).rank < Fintype.card I) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 2 ∧ ∀ θ, δ ≤ l1 p (q θ) := by
  sorry

theorem integrated_rank_bound {G A I J Θ : Type*} [MeasurableSpace G]
    [Fintype A] [Fintype I] [DecidableEq I] [Fintype J]
    (μ₀ : Measure G) [IsProbabilityMeasure μ₀]
    (k₀ : G → Law A) (hm₀ : ∀ z, AEStronglyMeasurable (fun g => (k₀ g).mass z) μ₀)
    (μ : Θ → Measure G) [∀ θ, IsProbabilityMeasure (μ θ)]
    (k : Θ → G → Law A)
    (hm : ∀ θ z, AEStronglyMeasurable (fun g => (k θ g).mass z) (μ θ))
    (bad : Θ → Prop) (m n : J → ℕ) (a δ : ℝ)
    (ha : 0 < a) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 2) (hc : 0 < detConstant I)
    (hcert : ∀ θ, bad θ → ∃ events : I → I → Finset A,
      δ * detConstant I ≤ |(eventMatrix (siteLaw μ₀ k₀ hm₀) events).det| ∧
      (eventMatrix (siteLaw (μ θ) (k θ) (hm θ)) events).rank < Fintype.card I) :
    let p := fun j => integratedLaw μ₀ k₀ hm₀ (m j)
    let q := fun θ j => integratedLaw (μ θ) (k θ) (hm θ) (m j)
    eventMass (dataLaw p n) (misleading p q bad n a) ≤
      (typeCount (fun j => Block A (m j)) n : ℝ) *
        (1 - δ ^ 2 / 8) ^ (∑ j, n j) / a := by
  sorry

theorem integrated_symmetry_bound {G A J Θ : Type*} [MeasurableSpace G]
    [Fintype A] [Fintype J]
    (μ₀ : Measure G) [IsProbabilityMeasure μ₀]
    (k₀ : G → Law A) (hm₀ : ∀ z, AEStronglyMeasurable (fun g => (k₀ g).mass z) μ₀)
    (μ : Θ → Measure G) [∀ θ, IsProbabilityMeasure (μ θ)]
    (k : Θ → G → Law A)
    (hm : ∀ θ z, AEStronglyMeasurable (fun g => (k θ g).mass z) (μ θ))
    (bad : Θ → Prop) (m n : J → ℕ) (a δ : ℝ)
    (ha : 0 < a) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 2)
    (hcert : ∀ θ, bad θ → ∃ s t : Finset A,
      δ ≤ |(∑ z ∈ s, (siteLaw μ₀ k₀ hm₀).mass z) -
        ∑ z ∈ t, (siteLaw μ₀ k₀ hm₀).mass z| ∧
      (∑ z ∈ s, (siteLaw (μ θ) (k θ) (hm θ)).mass z) =
        ∑ z ∈ t, (siteLaw (μ θ) (k θ) (hm θ)).mass z) :
    let p := fun j => integratedLaw μ₀ k₀ hm₀ (m j)
    let q := fun θ j => integratedLaw (μ θ) (k θ) (hm θ) (m j)
    eventMass (dataLaw p n) (misleading p q bad n a) ≤
      (typeCount (fun j => Block A (m j)) n : ℝ) *
        (1 - δ ^ 2 / 8) ^ (∑ j, n j) / a := by
  sorry

theorem integrated_certified_bound {G A J Θ : Type*} [MeasurableSpace G]
    [Fintype A] [Fintype J]
    (μ₀ : Measure G) [IsProbabilityMeasure μ₀]
    (k₀ : G → Law A) (hm₀ : ∀ z, AEStronglyMeasurable (fun g => (k₀ g).mass z) μ₀)
    (μ : Θ → Measure G) [∀ θ, IsProbabilityMeasure (μ θ)]
    (k : Θ → G → Law A)
    (hm : ∀ θ z, AEStronglyMeasurable (fun g => (k θ g).mass z) (μ θ))
    (bad : Θ → Prop) (m n : J → ℕ) (a δ : ℝ)
    (ha : 0 < a) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 2)
    (hcert : ∀ θ, bad θ →
      (∃ s t : Finset A,
        δ ≤ |(∑ z ∈ s, (siteLaw μ₀ k₀ hm₀).mass z) -
          ∑ z ∈ t, (siteLaw μ₀ k₀ hm₀).mass z| ∧
        (∑ z ∈ s, (siteLaw (μ θ) (k θ) (hm θ)).mass z) =
          ∑ z ∈ t, (siteLaw (μ θ) (k θ) (hm θ)).mass z) ∨
      (∃ r : ℕ, 0 < r ∧ ∃ events : Fin r → Fin r → Finset A,
        δ * ((r : ℝ) * r.factorial) ≤ |(eventMatrix (siteLaw μ₀ k₀ hm₀) events).det| ∧
        (eventMatrix (siteLaw (μ θ) (k θ) (hm θ)) events).rank < r) ∨
      (∃ r : ℕ, 0 < r ∧ ∃ events₁ events₂ : Fin r → Fin r → Finset A,
        δ * ((r : ℝ) * r.factorial) ≤
          |(eventMatrix (siteLaw μ₀ k₀ hm₀) events₁).det -
            (eventMatrix (siteLaw μ₀ k₀ hm₀) events₂).det| ∧
        eventMatrix (siteLaw (μ θ) (k θ) (hm θ)) events₁ =
          eventMatrix (siteLaw (μ θ) (k θ) (hm θ)) events₂)) :
    let p := fun j => integratedLaw μ₀ k₀ hm₀ (m j)
    let q := fun θ j => integratedLaw (μ θ) (k θ) (hm θ) (m j)
    eventMass (dataLaw p n) (misleading p q bad n a) ≤
      (typeCount (fun j => Block A (m j)) n : ℝ) *
        (1 - δ ^ 2 / 8) ^ (∑ j, n j) / a := by
  sorry

theorem block_card {A : Type*} [Fintype A] (m : ℕ) :
    Fintype.card (Block A m) = Fintype.card A ^ (m + 1) := by
  sorry

theorem log_tolerance_factor (T r : ℝ) (N : ℕ) (e : ℝ) :
    T * r ^ N / Real.exp (-e / 2) = T * r ^ N * Real.exp (e / 2) := by
  sorry

theorem exponential_envelope (T δ e : ℝ) (N : ℕ) (hT : 0 ≤ T)
    (hδ : 0 ≤ δ) (hδ2 : δ ≤ 2) :
    T * (1 - δ ^ 2 / 8) ^ N * Real.exp (e / 2) ≤
      T * Real.exp (-(N : ℝ) * δ ^ 2 / 8 + e / 2) := by
  sorry

theorem polynomial_exponential_envelope (d N : ℕ) (c : ℝ) (hc : 0 < c) :
    ((N : ℝ) + 1) ^ d * Real.exp (-2 * c * N) ≤
      ((d.factorial : ℝ) / c ^ d * Real.exp c) * Real.exp (-c * N) := by
  sorry

end MultilocusChallenge
