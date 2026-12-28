module
public import CamusQuartetStop.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace CamusQuartetStop
open Finset Filter
open scoped Classical
open MeasureTheory ProbabilityTheory

private lemma single_gap {Ω : Type*} [Fintype Ω] (p Z : Ω → ℝ) (d ε : ℝ)
    (hp : isLaw p) (hb : ∀ i, Z i ∈ Set.Icc (-1:ℝ) 1)
    (hε : 0 ≤ ε) (hm : (∑ i, p i * Z i) + ε ≤ d) :
    ∑ i, p i * Real.exp (ε * (Z i - d)) ≤ Real.exp (-(ε^2)/2) := by
  let : MeasurableSpace Ω := ⊤
  let : MeasurableSingletonClass Ω := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  let P := PMF.ofFintype (fun i => ENNReal.ofReal (p i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp.1 i), hp.2, ENNReal.ofReal_one])
  have law (X : Ω → ℝ) : ∫ i, X i ∂P.toMeasure = ∑ i, p i * X i := by
    rw [P.integral_eq_sum]
    exact sum_congr rfl fun i _ => by
      simp only [P, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hp.1 i), smul_eq_mul]
  have bound := (hasSubgaussianMGF_of_mem_Icc (μ := P.toMeasure)
    (measurable_of_finite Z).aemeasurable (Eventually.of_forall hb)).mgf_le ε
  rw [mgf, law, law] at bound
  norm_num at bound
  let m := ∑ i, p i * Z i
  calc
    _ = Real.exp (ε*(m-d)) * ∑ i, p i * Real.exp (ε*(Z i - m)) := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_left_comm _ (p i), ← Real.exp_add]
      ring_nf
    _ ≤ Real.exp (ε*(m-d)) * Real.exp (ε^2/2) :=
      mul_le_mul_of_nonneg_left bound (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add, Real.exp_le_exp]
      unfold m
      linarith only [mul_le_mul_of_nonneg_left hm hε]

private lemma sample_gap {Ω : Type*} [Fintype Ω] {ℓ : ℕ}
    (w : Fin ℓ → Ω → ℝ) (ε : ℝ) (hw : ∀ j x, 0 ≤ w j x)
    (hu : ∀ j, ∑ x, w j x ≤ Real.exp (-(ε^2)/2)) :
    ∑ x : Fin ℓ → Ω, ∏ j, w j (x j) ≤ Real.exp (-(ℓ : ℝ) * ε^2 / 2) := by
  rw [← Fintype.prod_sum (κ := fun _ : Fin ℓ => Ω) w]
  calc
    _ ≤ ∏ _ : Fin ℓ, Real.exp (-(ε^2)/2) :=
      prod_le_prod₀ (fun j _ => sum_nonneg fun x _ => hw j x) (fun j _ => hu j)
    _ = _ := by
      rw [prod_const, card_univ, Fintype.card_fin, ← Real.exp_natCast_mul]
      ring_nf

private lemma gap_le_excess (t : Resolution → ℝ) (q r : Resolution) :
    t q - t r ≤ excess t q := by
  unfold excess
  fin_cases r
  · exact le_max_left _ _
  · exact le_max_of_le_right (le_max_left _ _)
  · exact le_max_of_le_right (le_max_right _ _)

private lemma gap_exceeds (t : Resolution → ℝ) (q : Resolution) (d : ℝ)
    (h : d < excess t q) : ∃ r, d < t q - t r := by
  rw [excess, lt_max_iff, lt_max_iff] at h
  rcases h with h|h|h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩

private lemma directed_gap (t p : Resolution → ℝ) (q : Resolution) (ε η : ℝ)
    (hε : 0 < ε) (hη : 0 ≤ η)
    (bad : (ε + 2*η < excess p q ∧ excess t q = 0) ∨
      (2*ε + 4*η < excess t q ∧ ¬ ε + 2*η < excess p q)) :
    ∃ i r, r ≠ i ∧ t i - t r + (ε + 2*η) < p i - p r := by
  rcases bad with ⟨h,e⟩|⟨h,e⟩
  · obtain ⟨r,hr⟩ := gap_exceeds _ _ _ h
    refine ⟨q,r,?_,?_⟩
    · rintro rfl
      linarith
    · linarith [gap_le_excess t q r]
  · obtain ⟨r,hr⟩ := gap_exceeds _ _ _ h
    refine ⟨r,q,?_,?_⟩
    · rintro rfl
      linarith
    · linarith [gap_le_excess p q r, le_of_not_gt e]

private lemma gap_total {A : Type*} {ℓ : ℕ} (sample : Fin ℓ → A → Resolution)
    (hℓ : 0 < ℓ) (a : A) (q r : Resolution) :
    (∑ j, ((if sample j a = q then (1:ℝ) else 0) - (if sample j a = r then 1 else 0))) =
      (empiricalMass sample a q - empiricalMass sample a r) * ℓ := by
  have h : (ℓ : ℝ) ≠ 0 := by positivity
  rw [sum_sub_distrib, sum_boole, sum_boole, empiricalMass, empiricalMass, sub_mul,
    div_mul_cancel₀ _ h, div_mul_cancel₀ _ h]

theorem simultaneous_filter {A : Type*} [Fintype A] {ℓ : ℕ}
    (law : Fin ℓ → (A → Resolution) → ℝ) (truth : A → Resolution → ℝ)
    (hlaw : ∀ j, isLaw (law j)) (htruth : ∀ a, isLaw (truth a)) (hℓ : 0 < ℓ)
    (ε η : ℝ) (hε : 0 < ε) (hη : 0 ≤ η)
    (herror : ∀ j a q r,
      |countGapMean (law j) a q r - (truth a q - truth a r)| ≤ 2 * η) :
    simultaneousFailure law truth ε η ≤
      6 * (Fintype.card A : ℝ) * Real.exp (-(ℓ : ℝ) * ε^2 / 2) := by
  let Z (a : A) (q r : Resolution) (x : A → Resolution) :=
    (if x a = q then (1:ℝ) else 0) - (if x a = r then 1 else 0)
  let d (a : A) (q r : Resolution) :=
    ∑ i, truth a i * (((if i = q then (1:ℝ) else 0) - (if i = r then 1 else 0)) + (ε + 2*η))
  have expected (a q r) : d a q r = truth a q - truth a r + (ε + 2*η) := by
    simp [d, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, mul_ite, ← sum_mul,
      (htruth a).2]
  let w (a : A) (q r : Resolution) (j : Fin ℓ) (x : A → Resolution) :=
    law j x * Real.exp (ε * (Z a q r x - d a q r))
  have hw (a q r j x) : 0 ≤ w a q r j x :=
    mul_nonneg ((hlaw j).1 x) (Real.exp_pos _).le
  have bound (a q r j) : ∑ x, w a q r j x ≤ Real.exp (-(ε^2)/2) := by
    refine single_gap _ (Z a q r) (d a q r) ε (hlaw j) ?_ hε.le ?_
    · intro x
      unfold Z
      split_ifs <;> norm_num
    · change countGapMean (law j) a q r + ε ≤ d a q r
      rw [expected]
      linarith only [(abs_le.mp (herror j a q r)).2]
  let W (x : Fin ℓ → A → Resolution) (a : A) (q r : Resolution) :=
    ∏ j, w a q r j (x j)
  have nn (x a q r) : 0 ≤ W x a q r := prod_nonneg fun j _ => hw a q r j (x j)
  unfold simultaneousFailure
  calc
    _ ≤ ∑ x, ∑ a, ∑ q, ∑ r ∈ univ.erase q, W x a q r := by
      refine sum_le_sum fun x _ => ?_
      have rn (a q) : 0 ≤ ∑ r ∈ univ.erase q, W x a q r := sum_nonneg fun r _ => nn x a q r
      have qn (a) : 0 ≤ ∑ q, ∑ r ∈ univ.erase q, W x a q r := sum_nonneg fun q _ => rn a q
      split_ifs with h
      · obtain ⟨a,q,bad⟩ := h
        obtain ⟨i,r,hri,large⟩ := directed_gap (truth a) (empiricalMass x a) q ε η hε hη bad
        refine le_trans ?_ (single_le_sum (fun a _ => qn a) (mem_univ a))
        refine le_trans ?_ (single_le_sum (fun q _ => rn a q) (mem_univ i))
        refine le_trans ?_ (single_le_sum (fun r _ => nn x a i r)
          (mem_erase.mpr ⟨hri, mem_univ r⟩))
        unfold W w
        rw [prod_mul_distrib, ← Real.exp_sum, ← mul_sum, sum_sub_distrib, sum_const,
          card_univ, Fintype.card_fin, nsmul_eq_mul]
        apply le_mul_of_one_le_right (prod_nonneg fun j _ => (hlaw j).1 (x j))
        apply Real.one_le_exp_iff.mpr
        apply mul_nonneg hε.le
        unfold Z
        rw [expected, gap_total x hℓ, mul_comm _ (ℓ : ℝ), ← mul_sub]
        exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr large.le)
      · exact sum_nonneg fun a _ => qn a
    _ = ∑ a, ∑ q, ∑ r ∈ univ.erase q, ∑ x, W x a q r := by
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun q _ => sum_comm
    _ ≤ ∑ _ : A, ∑ q : Resolution, ∑ _ ∈ univ.erase q,
          Real.exp (-(ℓ : ℝ) * ε^2 / 2) := by
      exact sum_le_sum fun a _ => sum_le_sum fun q _ => sum_le_sum fun r _ =>
        sample_gap _ ε (hw a q r) (bound a q r)
    _ = _ := by
      simp [card_erase_of_mem, Resolution]
      ring

end CamusQuartetStop
