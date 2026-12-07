module

public import QuartetReplication.Moments
public import QuartetReplication.Stems

@[expose] public section

open scoped BigOperators
open Finset

namespace QuartetReplication

variable {I K Ω : Type*} [finiteI : Fintype I] [finiteK : Fintype K] [finiteΩ : Fintype Ω]

theorem product_success_lower {J : Type*} (s : Finset J) (b : J → ℝ)
    (hb0 : ∀ j ∈ s, 0 ≤ b j) (hb1 : ∀ j ∈ s, b j ≤ 1) :
    1 - ∑ j ∈ s, b j ≤ ∏ j ∈ s, (1 - b j) := by
  classical
  revert hb0 hb1
  induction s using Finset.induction_on with
  | empty => intro _ _; simp
  | @insert a s ha ih =>
    intro hb0 hb1
    have ha0 := hb0 a (mem_insert_self a s)
    have ha1 := hb1 a (mem_insert_self a s)
    have hs0 : ∀ j ∈ s, 0 ≤ b j := fun j hj => hb0 j (mem_insert_of_mem hj)
    have hs1 : ∀ j ∈ s, b j ≤ 1 := fun j hj => hb1 j (mem_insert_of_mem hj)
    have hsum : 0 ≤ ∑ j ∈ s, b j := sum_nonneg hs0
    have hmul := mul_le_mul_of_nonneg_left (ih hs0 hs1) (sub_nonneg.mpr ha1)
    rw [sum_insert ha, prod_insert ha]
    nlinarith [mul_nonneg ha0 hsum]

theorem stemSuccess_bounds (b : Fin 4 → ℝ) (hb0 : ∀ i, 0 ≤ b i)
    (hb1 : ∀ i, b i ≤ 1) :
    0 ≤ stemSuccess b ∧ stemSuccess b ≤ 1 ∧ 1 - ∑ i, b i ≤ stemSuccess b := by
  refine ⟨prod_nonneg fun i _ => sub_nonneg.mpr (hb1 i), ?_, ?_⟩
  · exact prod_le_one₀ (fun i _ => sub_nonneg.mpr (hb1 i)) (fun i _ => by linarith [hb0 i])
  · exact product_success_lower univ b (fun i _ => hb0 i) (fun i _ => hb1 i)

theorem four_stem_weighted_bounds (b : Fin 4 → ℝ) (n : Fin 4 → ℕ) (T : ℝ)
    (p : K → ℝ) (q : Ω → ℝ) (w : I → ℝ) (f : K → ℝ) (x : I → Ω → ℝ)
    (hb0 : ∀ i, 0 ≤ b i) (hb1 : ∀ i, b i ≤ 1)
    (hbt : ∀ i, b i ≤ Real.exp (-T) * kingmanMGF (n i))
    (hp : ∀ k, 0 ≤ p k) (hq : ∀ ω, 0 ≤ q ω) (hw : ∀ i, 0 ≤ w i)
    (hm : ∀ i, energy q (x i) = energy p f) :
    (1 - 12 * Real.exp (-T)) * (totalWeight w) ^ 2 * energy p f ≤
        energy (mixtureMass (stemSuccess b) p q) (weightedScore w (mixtureScore f x)) ∧
      energy (mixtureMass (stemSuccess b) p q) (weightedScore w (mixtureScore f x)) ≤
        (totalWeight w) ^ 2 * energy p f := by
  have hb := stemSuccess_bounds b hb0 hb1
  have hclose := four_stems b T (stemSuccess b)
    (fun i => finite_stem_tail (n i) T (b i) (hbt i)) hb.2.2
  constructor
  · exact uniform_near_maximum (stemSuccess b) (12 * Real.exp (-T)) p q w f x
      hb.2.1 hclose hp hq
  · have hmix : ∀ z, 0 ≤ mixtureMass (stemSuccess b) p q z := by
      intro z
      cases z with
      | inl k => exact mul_nonneg hb.1 (hp k)
      | inr ω => exact mul_nonneg (sub_nonneg.mpr hb.2.1) (hq ω)
    apply weighted_energy_le _ w _ _ hmix hw
    intro i
    have heq : energy (mixtureMass (stemSuccess b) p q) (mixtureScore f x i) =
        stemSuccess b * energy p f + (1 - stemSuccess b) * energy q (x i) := by
      simp only [energy, Fintype.sum_sum_type, mixtureMass, mixtureScore, mul_assoc, ← mul_sum]
    rw [heq, hm]
    ring

omit finiteK finiteΩ in theorem mixture_mass_nonneg (r : ℝ) (p : K → ℝ) (q : Ω → ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hp : ∀ k, 0 ≤ p k) (hq : ∀ ω, 0 ≤ q ω) :
    ∀ z, 0 ≤ mixtureMass r p q z := by
  intro z
  cases z with
  | inl k => exact mul_nonneg hr0 (hp k)
  | inr ω => exact mul_nonneg (sub_nonneg.mpr hr1) (hq ω)

theorem mixture_mass_one (r : ℝ) (p : K → ℝ) (q : Ω → ℝ)
    (hp : ∑ k, p k = 1) (hq : ∑ ω, q ω = 1) :
    (∑ z, mixtureMass r p q z) = 1 := by
  simp only [Fintype.sum_sum_type, mixtureMass, ← mul_sum, hp, hq]
  ring

omit finiteI in theorem mixture_coordinate_energy (r : ℝ) (p : K → ℝ) (q : Ω → ℝ)
    (f : K → ℝ) (x : I → Ω → ℝ) (v : ℝ)
    (hp : energy p f = v) (hx : ∀ i, energy q (x i) = v) (i : I) :
    energy (mixtureMass r p q) (mixtureScore f x i) = v := by
  have h : energy (mixtureMass r p q) (mixtureScore f x i) =
      r * energy p f + (1 - r) * energy q (x i) := by
    simp only [energy, Fintype.sum_sum_type, mixtureMass, mixtureScore, mul_assoc, ← mul_sum]
  rw [h, hp, hx]
  ring

omit finiteI in theorem mixture_coordinate_mean (r : ℝ) (p : K → ℝ) (q : Ω → ℝ)
    (f : K → ℝ) (x : I → Ω → ℝ)
    (hp : mean p f = 0) (hx : ∀ i, mean q (x i) = 0) (i : I) :
    mean (mixtureMass r p q) (mixtureScore f x i) = 0 := by
  have h : mean (mixtureMass r p q) (mixtureScore f x i) =
      r * mean p f + (1 - r) * mean q (x i) := by
    simp only [mean, Fintype.sum_sum_type, mixtureMass, mixtureScore, mul_assoc, ← mul_sum]
  rw [h, hp, hx]
  ring

theorem test_mixture_error (r a b : ℝ) (_hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    |(r * a + (1 - r) * b) - a| ≤ 1 - r := by
  have hnonneg : 0 ≤ 1 - r := sub_nonneg.mpr hr1
  have hl := mul_le_mul_of_nonneg_left (show -1 ≤ b - a by linarith) hnonneg
  have hu := mul_le_mul_of_nonneg_left (show b - a ≤ 1 by linarith) hnonneg
  apply abs_le.mpr
  constructor <;> nlinarith

theorem simultaneous_coupling (ε : ℝ) (_hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (L : ℕ) :
    1 - (L : ℝ) * ε ≤ (1 - ε) ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    have h := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hε1)
    have hcross : 0 ≤ (L : ℝ) * ε ^ 2 := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    rw [pow_succ]
    push_cast
    nlinarith

theorem replicated_log_score (w : I → ℝ) (counts : K → ℝ) (logp : K → ℝ) :
    (∑ i, w i * ∑ k, counts k * logp k) =
      totalWeight w * ∑ k, counts k * logp k := by
  exact (sum_mul ..).symm

theorem replicated_contrast (W l₀ l₁ : ℝ) :
    2 * (W * l₁ - W * l₀) = W * (2 * (l₁ - l₀)) := by ring

theorem effective_replication_bound (V W v r : ℝ) (hV : 0 < V)
    (hr : 0 < r) (hbound : r * W ^ 2 * v ≤ V) :
    W ^ 2 * v / V ≤ 1 / r := by
  apply (div_le_div_iff₀ hV hr).2
  nlinarith

end QuartetReplication
