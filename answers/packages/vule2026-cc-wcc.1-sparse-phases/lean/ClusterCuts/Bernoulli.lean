module

public import ClusterCuts.BernoulliBase

public noncomputable section

namespace ClusterCuts

open Finset
open scoped Classical

variable {E : Type} [DecidableEq E]

private theorem chance_low_pair_le (U : Finset E) (p : E → ℝ)
    (hp : ∀ e ∈ U, p e ∈ Set.Icc 0 1)
    (A B : Finset E) (q t : ℝ) (hq : 0 ≤ q) (hq' : q < 1)
    (ha : A ⊆ U) (hb : B ⊆ U) (h : ∀ e ∈ B, p e = q) (small : (A ∩ B).card ≤ 1) :
    chance U p (fun G => ((G ∩ A).card : ℝ) ≤ t ∧ ((G ∩ B).card : ℝ) ≤ t) ≤
      chance U p (fun G => ((G ∩ A).card : ℝ) ≤ t) *
        chance U p (fun G => ((G ∩ B).card : ℝ) ≤ t) / (1 - q) := by
  let ev := fun G : Finset E => (G.card : ℝ) ≤ t
  have rest : B \ A ⊆ U := sdiff_subset.trans hb
  have common : A ∩ B ⊆ U := inter_subset_right.trans hb
  have sep : Disjoint (B \ A) (A ∩ B) := sdiff_disjoint.mono_right inter_subset_left
  have hrest :
      chance U p (fun G => ev (G ∩ (B \ A))) * (1 - q) ≤
        chance U p (fun G => ev (G ∩ B)) := by
    have absent := chance_no_hits U p (A ∩ B) q common
      (fun e he => h e (mem_inter.mp he).2)
    have absBound : 1 - q ≤ (1 - q) ^ (A ∩ B).card := by
      simpa using pow_le_pow_of_le_one (sub_nonneg.mpr hq'.le) (sub_le_self 1 hq) small
    apply le_trans (mul_le_mul_of_nonneg_left (absBound.trans absent.ge) (chance_nonneg U p hp _))
    rw [← chance_independent U p _ _ rest common sep ev (fun G => G = ∅)]
    apply chance_mono U p hp
    intro G _ hG
    have same : G ∩ B = G ∩ (B \ A) := by
      ext e
      have hz : e ∉ G ∩ (A ∩ B) := by rw [hG.2]; exact notMem_empty e
      simp only [mem_inter, mem_sdiff] at hz ⊢
      tauto
    rw [same]
    exact hG.1
  apply (le_div_iff₀ (sub_pos.mpr hq')).mpr
  have pair : chance U p (fun G => ev (G ∩ A) ∧ ev (G ∩ B)) ≤
      chance U p (fun G => ev (G ∩ A) ∧ ev (G ∩ (B \ A))) := by
    apply chance_mono U p hp
    intro G _ hG
    refine ⟨hG.1, le_trans ?_ hG.2⟩
    exact Nat.cast_le.mpr (card_le_card (inter_subset_inter (by rfl) sdiff_subset))
  apply le_trans (mul_le_mul_of_nonneg_right pair (sub_nonneg.mpr hq'.le))
  rw [chance_independent U p _ _ ha rest disjoint_sdiff ev ev, mul_assoc]
  exact mul_le_mul_of_nonneg_left hrest (chance_nonneg U p hp _)

private theorem chance_sum_indicator (U : Finset E) (p : E → ℝ) (ev : Finset E → Prop) :
    (∑ G ∈ U.powerset, graphMass U p G * (if ev G then 1 else 0)) = chance U p ev := by
  simp only [chance, sum_filter, mul_ite, mul_one, mul_zero]

private theorem chance_second_moment {ι : Type*} (U : Finset E) (p : E → ℝ) (I : Finset ι)
    (ev : ι → Finset E → Prop) (s q : ℝ) (hq : q < 1)
    (single : ∀ i ∈ I, chance U p (ev i) = s)
    (pair : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      chance U p (fun G => ev i G ∧ ev j G) ≤ s * s / (1 - q)) :
    (∑ G ∈ U.powerset, graphMass U p G *
      (∑ i ∈ I, if ev i G then (1 : ℝ) else 0)^2) ≤
      (I.card : ℝ) * s + ((I.card : ℝ) * s)^2 / (1 - q) := by
  have pos := sub_pos.mpr hq
  calc
    _ = ∑ i ∈ I, ∑ j ∈ I, chance U p (fun G => ev i G ∧ ev j G) := by
      simp only [sq, sum_mul_sum]
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [← chance_sum_indicator]
      apply sum_congr rfl
      intro G _
      by_cases a : ev i G <;> by_cases b : ev j G <;> simp [a, b]
    _ ≤ ∑ i ∈ I, ∑ j ∈ I, ((if j = i then s else 0) + s * s / (1 - q)) := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      by_cases eq : j = i
      · subst j
        simp only [and_self, single i hi, ite_true, le_add_iff_nonneg_right]
        exact div_nonneg (mul_self_nonneg _) pos.le
      · simpa only [eq, ite_false, zero_add] using pair i hi j hj (Ne.symm eq)
    _ = _ := by
      have row (i : ι) (hi : i ∈ I) :
          (∑ j ∈ I, ((if j = i then s else 0) + s * s / (1 - q))) =
            s + I.card * (s * s / (1 - q)) := by
        rw [sum_add_distrib, sum_ite_eq', ite_eq_left hi, sum_const, nsmul_eq_mul]
      rw [sum_congr rfl row, sum_const, nsmul_eq_mul]
      ring

private theorem chance_none_le {ι : Type*} (U : Finset E) (p : E → ℝ)
    (hp : ∀ e ∈ U, p e ∈ Set.Icc 0 1) (I : Finset ι)
    (ev : ι → Finset E → Prop) (s q : ℝ) (hq : q < 1)
    (single : ∀ i ∈ I, chance U p (ev i) = s)
    (pair : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      chance U p (fun G => ev i G ∧ ev j G) ≤ s * s / (1 - q))
    (positive : 0 < I.card * s) :
    chance U p (fun G => ¬ ∃ i ∈ I, ev i G) ≤ 1 / (I.card * s) + q / (1 - q) := by
  let X := fun G : Finset E => ∑ i ∈ I, if ev i G then (1 : ℝ) else 0
  let μ : ℝ := I.card * s
  have first : (∑ G ∈ U.powerset, graphMass U p G * X G) = μ := by
    simp only [X, mul_sum]
    rw [sum_comm]
    simp only [chance_sum_indicator, sum_congr rfl single, sum_const, nsmul_eq_mul, μ]
  have second : (∑ G ∈ U.powerset, graphMass U p G * (X G)^2) ≤ μ + μ^2 / (1 - q) :=
    chance_second_moment U p I ev s q hq single pair
  have variance :
      (∑ G ∈ U.powerset, graphMass U p G * (X G - μ)^2) =
        (∑ G ∈ U.powerset, graphMass U p G * (X G)^2) - μ^2 := by
    have expand (G : Finset E) (_ : G ∈ U.powerset) :
        graphMass U p G * (X G - μ)^2 = graphMass U p G * (X G)^2 -
          graphMass U p G * X G * (2 * μ) + graphMass U p G * μ^2 := by ring
    rw [sum_congr rfl expand, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul,
      first, graphMass_sum]
    ring
  have pos : 0 < μ := positive
  have pos' := sub_pos.mpr hq
  apply (mul_le_mul_iff_left₀ (pow_pos pos 2)).mp
  calc
    _ ≤ ∑ G ∈ U.powerset, graphMass U p G * (X G - μ)^2 := by
      rw [chance, sum_filter, sum_mul]
      apply sum_le_sum
      intro G hG
      by_cases none : ¬ ∃ i ∈ I, ev i G
      · have zero : X G = 0 := by
          apply sum_eq_zero
          intro i hi
          exact ite_eq_right (fun h => none ⟨i, hi, h⟩)
        simp [none, zero]
      · rw [ite_eq_right none, zero_mul]
        exact mul_nonneg (graphMass_nonneg U p hp G (mem_powerset.mp hG)) (sq_nonneg _)
    _ ≤ μ + μ^2 / (1 - q) - μ^2 := by rw [variance]; linarith
    _ = _ := by
      change _ = (1 / μ + q / (1 - q)) * μ^2
      field_simp
      ring

theorem chance_no_low_le {ι : Type*} (U : Finset E) (p : E → ℝ)
    (hp : ∀ e ∈ U, p e ∈ Set.Icc 0 1) (I : Finset ι) (D : ι → Finset E)
    (n : ℕ) (q t : ℝ) (hq : 0 ≤ q) (hq' : q < 1)
    (sub : ∀ i ∈ I, D i ⊆ U) (size : ∀ i ∈ I, (D i).card = n)
    (prob : ∀ i ∈ I, ∀ e ∈ D i, p e = q)
    (overlap : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (D i ∩ D j).card ≤ 1)
    (positive : 0 < I.card * binTail n q t) :
    chance U p (fun G => ¬ ∃ i ∈ I, ((G ∩ D i).card : ℝ) ≤ t) ≤
      1 / (I.card * binTail n q t) + q / (1 - q) := by
  let ev := fun i G => ((G ∩ D i).card : ℝ) ≤ t
  have single (i : ι) (hi : i ∈ I) : chance U p (ev i) = binTail n q t := by
    unfold ev
    rw [chance_binTail U p (D i) q t (sub i hi) (prob i hi), size i hi]
  apply chance_none_le U p hp I ev _ q hq' single _ positive
  intro i hi j hj ne
  rw [← single i hi]
  apply (chance_low_pair_le U p hp (D i) (D j) q t hq hq' (sub i hi) (sub j hj)
    (prob j hj) (overlap i hi j hj ne)).trans
  change chance U p (ev i) * chance U p (ev j) / (1 - q) ≤ _
  rw [single i hi, single j hj]

end ClusterCuts
