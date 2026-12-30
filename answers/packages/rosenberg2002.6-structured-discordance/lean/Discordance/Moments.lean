module

public import Discordance.Patterns

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset
open scoped Classical

namespace Discordance.Proof

variable {J : Type*} [Fintype J]

lemma moment_step (u : J → ℝ) (n : J → ℕ) (j : J) :
    moment u (n + Pi.single j 1) = moment u n * u j := by
  simp only [moment, Pi.add_apply, pow_add, prod_mul_distrib]
  congr 1
  calc
    _ = ∏ k, if k = j then u k else 1 := prod_congr rfl (fun k _ => by
      by_cases hk : k = j <;> simp [hk])
    _ = u j := by simp

lemma degree_step (n : J → ℕ) (j : J) :
    degreeOf (n + Pi.single j 1) = degreeOf n + 1 := by
  simp [degreeOf, Pi.single_apply, sum_add_distrib]

/-- `lem:separate` Moments up to one less than the support size separate finite signed weights. -/
theorem separate_weights (U : Finset (J → ℝ)) (w : (J → ℝ) → ℝ)
    (hm : ∀ n, degreeOf n < U.card → ∑ x ∈ U, moment x n * w x = 0) :
    ∀ u ∈ U, w u = 0 := by
  induction U using Finset.strongInductionOn generalizing w
  rename_i U ih
  ·
    intro u hu
    by_cases h : ∀ x ∈ U, x = u
    · rw [eq_singleton_iff_unique_mem.mpr ⟨hu, h⟩] at hm
      simpa [moment] using hm 0 (by simp [degreeOf])
    · push Not at h
      obtain ⟨v, hv, hne⟩ := h
      obtain ⟨j, hj⟩ : ∃ j, v j ≠ u j := by
        by_contra! hh
        exact hne (funext hh)
      let w' := fun x : J → ℝ => (x j - v j) * w x
      have hzero (n : J → ℕ) (hn : degreeOf n < (U.erase v).card) :
          ∑ x ∈ U.erase v, moment x n * w' x = 0 := by
        have hd := card_erase_lt_of_mem hv
        have h₁ := hm n (hn.trans hd)
        have h₂ := hm (n + Pi.single j 1) (by rw [degree_step]; omega)
        calc
          _ = ∑ x ∈ U, moment x n * w' x := by
            rw [sum_erase_eq_sub hv]
            simp [w']
          _ = ∑ x ∈ U, moment x (n + Pi.single j 1) * w x -
              v j * (∑ x ∈ U, moment x n * w x) := by
            rw [mul_sum, ← sum_sub_distrib]
            refine sum_congr rfl fun x _ => ?_
            rw [moment_step]
            dsimp [w']
            ring
          _ = 0 := by rw [h₁, h₂, mul_zero, sub_zero]
      have hw := ih _ (erase_ssubset hv) w' hzero u (mem_erase.mpr ⟨hne.symm, hu⟩)
      exact (mul_eq_zero.mp hw).resolve_left (sub_ne_zero.mpr hj.symm)

variable {I : Type*} [Fintype I]

omit [Fintype J] in
lemma node_mem (x : I → J → ℝ) (S : Finset I) : node x S ∈ nodes x :=
  mem_image_of_mem _ (mem_univ _)

omit [Fintype J] in
lemma node_card (x : I → J → ℝ) : (nodes x).card ≤ 2 ^ Fintype.card I := by
  unfold nodes
  rw [← Fintype.card_finset, ← card_univ]
  exact card_image_le

omit [Fintype J] in
lemma one_node (x : I → J → ℝ) : (1 : J → ℝ) ∈ nodes x := by
  have h : node x ∅ = 1 := by ext j; simp [node]
  exact h ▸ node_mem x ∅

variable [DecidableEq I]

omit [Fintype J] in
lemma spectrum_away (x : I → J → ℝ) (f : Finset I → ℝ) {u : J → ℝ}
    (hu : u ∉ nodes x) : spectrum x f u = 0 := by
  refine sum_eq_zero fun S _ => ?_
  have hn : node x S ≠ u := fun h => hu (h ▸ node_mem x S)
  simp [hn]

/-- `lem:grouped` A panel is the moment sequence of its signed spectrum. -/
theorem observation_sum (x : I → J → ℝ) (f : Finset I → ℝ)
    (U : Finset (J → ℝ)) (hu : nodes x ⊆ U) (n : J → ℕ) :
    observation x f n = ∑ u ∈ U, moment u n * spectrum x f u := by
  unfold observation
  rw [expected_contrast]
  simp only [spectrum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [sum_eq_single_of_mem (node x S) (hu (node_mem _ _)) (fun b _ h => by simp [Ne.symm h])]
  simp only [↓reduceIte]
  congr 1
  unfold moment node
  rw [prod_comm]
  simp only [prod_pow]

end Discordance.Proof
