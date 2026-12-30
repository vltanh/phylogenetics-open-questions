module

public import Discordance.Rates
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset
open scoped Classical

namespace Discordance.Proof


variable {I K J : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

lemma lift_coefficients (x : I → J → ℝ) (w : (J → ℝ) → ℝ) :
    ∃ f : Finset I → ℝ, ∀ u ∈ nodes x, spectrum x f u = w u := by
  let A (u : J → ℝ) := univ.filter (fun S => node x S = u)
  let c (S : Finset I) := w (node x S) / (A (node x S)).card
  refine ⟨subsetSum c, fun u hu => ?_⟩
  obtain ⟨S, hS⟩ := node_of_mem hu
  have hpos := card_pos.mpr (show (A u).Nonempty from
    ⟨S, mem_filter.mpr ⟨mem_univ _, hS⟩⟩)
  calc
    _ = ∑ T ∈ A u, c T := by simp only [spectrum, recover_contrast, A, sum_filter]
    _ = ∑ _T ∈ A u, w u / (A u).card :=
      sum_congr rfl (fun T hT => by simp only [c, (mem_filter.mp hT).2])
    _ = w u := by
      rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hpos.ne')]

lemma split_weight (x : I → J → ℝ) (y : K → J → ℝ) (w : (J → ℝ) → ℝ) :
    ∃ (f : Finset I → ℝ) (g : Finset K → ℝ),
      ∀ u ∈ nodes x ∪ nodes y, spectrum x f u - spectrum y g u = w u := by
  obtain ⟨f, hf⟩ := lift_coefficients x w
  obtain ⟨g, hg⟩ := lift_coefficients y (fun u => spectrum x f u - w u)
  refine ⟨f, g, fun u hu => ?_⟩
  by_cases h : u ∈ nodes y
  · rw [hg u h, sub_sub_cancel]
  rw [spectrum_away _ _ h, hf u ((mem_union.mp hu).resolve_right h), sub_zero]

lemma interior {v d : ℝ} (h : |v| < d / 2) : 0 < 1 / 2 + v / d ∧ 1 / 2 + v / d < 1 := by
  obtain ⟨hl, hu⟩ := abs_lt.mp h
  have hd : 0 < d := by linarith
  have h₁ : -(1 / 2) < v / d := (lt_div_iff₀ hd).mpr (by linarith)
  have h₂ : v / d < 1 / 2 := (div_lt_iff₀ hd).mpr (by linarith)
  constructor <;> linarith

variable [Fintype J]

lemma affine_response (a : I → J → ℝ) (f : Finset I → ℝ) (t : J → ℝ) (d : ℝ) :
    responseAt a (fun B => 1 / 2 + f B / d) t = 1 / 2 + responseAt a f t / d := by
  simp only [responseAt, expected, mul_add, ← mul_assoc, sum_add_distrib, div_eq_mul_inv, ← sum_mul,
    one_mul, pattern_total]

lemma sampling_null {T : Type*} [Fintype T] (U : Finset (J → ℝ)) (grid : T → J → ℝ)
    (h : Fintype.card T < U.card) :
    ∃ w : (J → ℝ) → ℝ, (∃ u ∈ U, w u ≠ 0) ∧
      ∀ k, (∑ u ∈ U, Real.exp (∑ j, Real.log (u j) * grid k j) * w u) = 0 := by
  let V (u : ↥U) (k : T) := Real.exp (∑ j, Real.log (u.val j) * grid k j)
  have hd : ¬ LinearIndependent ℝ V := by
    intro hl
    have hb := hl.fintype_card_le_finrank
    rw [Fintype.card_coe, Module.finrank_pi] at hb
    exact h.not_ge hb
  obtain ⟨w, hw, u, hu⟩ := Fintype.not_linearIndependent_iff.mp hd
  refine ⟨fun x => if hx : x ∈ U then w ⟨x, hx⟩ else 0,
    ⟨u.val, u.property, by simpa only [dite_eq_left u.property] using hu⟩, fun k => ?_⟩
  rw [sum_subtype U (p := fun x => x ∈ U) (fun _ => Iff.rfl)]
  have he := congrFun hw k
  rw [Finset.sum_apply] at he
  simpa only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, dite_eq_left (Subtype.property _),
    mul_comm, V] using he

/-- `thm:minimax` Any smaller exposure design can miss an interior binary pair of models. -/
theorem sampling_lower_bound {T : Type*} [Fintype T]
    (a : I → J → ℝ) (b : K → J → ℝ) (grid : T → J → ℝ)
    (h : Fintype.card T < (nodes (survival a) ∪ nodes (survival b)).card) :
    ∃ (F : Finset I → ℝ) (G : Finset K → ℝ), (∀ B, 0 < F B ∧ F B < 1) ∧
      (∀ B, 0 < G B ∧ G B < 1) ∧ (∀ k, responseAt a F (grid k) = responseAt b G (grid k)) ∧
      ∃ n, degreeOf n < (nodes (survival a) ∪ nodes (survival b)).card ∧
        observation (survival a) F n ≠ observation (survival b) G n := by
  let U := nodes (survival a) ∪ nodes (survival b)
  obtain ⟨w, ⟨u, hu, hne⟩, hw⟩ := sampling_null U grid h
  obtain ⟨f, g, he⟩ := split_weight (survival a) (survival b) w
  let d := 2 * (1 + (∑ B, |f B|) + ∑ B, |g B|)
  let F (B) := 1 / 2 + f B / d
  let G (B) := 1 / 2 + g B / d
  have hf := sum_nonneg (s := univ) (fun B _ => abs_nonneg (f B))
  have hg := sum_nonneg (s := univ) (fun B _ => abs_nonneg (g B))
  have hd : d ≠ 0 := by unfold d; linarith
  refine ⟨F, G, fun B => interior ?_, fun B => interior ?_, ?_, ?_⟩
  · have hle := single_le_sum (fun C _ => abs_nonneg (f C)) (mem_univ B)
    unfold d
    linarith
  · have hle := single_le_sum (fun C _ => abs_nonneg (g C)) (mem_univ B)
    unfold d
    linarith
  · intro k
    have hzero : responseAt a f (grid k) - responseAt b g (grid k) = 0 := by
      rw [continuous_moments _ _ _ U subset_union_left,
        continuous_moments _ _ _ U subset_union_right, ← sum_sub_distrib, ← hw k]
      refine sum_congr rfl (fun v hv => ?_)
      rw [← mul_sub, he v (by simpa only [U, mem_union] using hv)]
    rw [affine_response, affine_response, sub_eq_zero.mp hzero]
  · by_contra! hnone
    have hm : spectrum (survival a) f = spectrum (survival b) g := by
      apply (spectral_match _ _ _ _).mp
      intro n hn
      have hz := hnone n hn
      rw [← grid_response, ← grid_response, affine_response, affine_response] at hz
      rw [← grid_response, ← grid_response]
      exact (div_left_inj₀ hd).mp (add_left_cancel hz)
    rw [← he u (by simpa only [U, mem_union] using hu), hm, sub_self] at hne
    exact hne rfl

end Discordance.Proof
