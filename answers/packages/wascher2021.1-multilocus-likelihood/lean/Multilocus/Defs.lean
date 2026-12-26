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

/-! Finite experiments, independent blocks, and their empirical-type codes. -/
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
