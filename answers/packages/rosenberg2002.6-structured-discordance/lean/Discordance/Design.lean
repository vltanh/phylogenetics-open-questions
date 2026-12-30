module

public import Discordance.Cube

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset

namespace Discordance.Proof

variable {I : Type*} [DecidableEq I] [Fintype I]

lemma panel_step (z : I → ℝ) (f : Finset I → ℝ) (i : I) (n : I → ℕ) :
    observation (diagonal z) f (n + Pi.single i 1 + Pi.single i 1) -
      observation (diagonal z) f (n + Pi.single i 1) =
    z i * (observation (diagonal z) f (n + Pi.single i 1) -
      observation (diagonal z) f n) := by
  have hs (S : Finset I) (m : I → ℕ) :
      (∏ j ∈ S, z j ^ (m + Pi.single i 1 : I → ℕ) j) =
        (∏ j ∈ S, z j ^ m j) * (if i ∈ S then z i else 1) := by
    simp only [Pi.add_apply, pow_add, prod_mul_distrib]
    congr 1
    calc
      _ = ∏ j ∈ S, if j = i then z j else 1 := prod_congr rfl (fun j _ => by
        by_cases h : j = i <;> simp [h])
      _ = _ := prod_ite_eq' _ _ _
  simp only [observation, expected_contrast, diagonal_moment, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [hs, hs]
  by_cases h : i ∈ S <;> simp only [h, ↓reduceIte] <;> ring

omit [Fintype I] in
lemma face_insert {B : Finset I} {i : I} (h : i ∉ B) :
    face (insert i B) = face B + Pi.single i 1 := by
  funext j
  by_cases he : j = i <;> simp [face, he, h]

/-- `thm:adaptive` One additional exposure along a nonconstant edge recovers the survival. -/
theorem edge_survival (z : I → ℝ) (f : Finset I → ℝ) (i : I) (B : Finset I)
    (h : i ∉ B) (he : cube z f (insert i B) ≠ cube z f B) :
    z i = (probeLaw z f i B - cube z f (insert i B)) /
      (cube z f (insert i B) - cube z f B) := by
  apply (eq_div_iff (sub_ne_zero.mpr he)).mpr
  unfold cube probeLaw
  rw [face_insert h]
  exact (panel_step _ _ _ _).symm

lemma diagonal_term (z : I → ℝ) (f : Finset I → ℝ) (n : I → ℕ) (S : Finset I) :
    (∏ i ∈ S, (1 - z i ^ n i)) * exchangeContrast f S =
    (∏ i ∈ S, ((1 - z i ^ n i) / (1 - z i))) * contrast (cube z f) S := by
  rw [cube_contrast, ← mul_assoc, prod_div_distrib]
  by_cases h : ∃ i ∈ S, z i = 1
  · obtain ⟨i, hi, he⟩ := h
    rw [prod_eq_zero hi (by rw [he, one_pow, sub_self]), zero_mul, zero_div, zero_mul, zero_mul]
  · push Not at h
    rw [div_mul_cancel₀ _ (prod_ne_zero_iff.mpr (fun i hi => sub_ne_zero.mpr (h i hi).symm))]

lemma diagonal_unique (z w : I → ℝ) (f g : Finset I → ℝ)
    (hc : cube z f = cube w g)
    (he : ∀ i, active (cube z f) i → z i = w i) :
    observation (diagonal z) f = observation (diagonal w) g := by
  funext n
  rw [diagonal_expansion, diagonal_expansion]
  refine sum_congr rfl fun S _ => ?_
  rw [diagonal_term, diagonal_term w, ← hc]
  by_cases h : contrast (cube z f) S = 0
  · rw [h, mul_zero, mul_zero]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  rw [he i ((active_iff _ _).mpr ⟨S, hi, h⟩)]

lemma probe_agreement (z w : I → ℝ) (f g : Finset I → ℝ)
    (hc : cube z f = cube w g)
    (hp : ∀ i, active (cube z f) i →
      ∃ B, i ∉ B ∧ cube z f (insert i B) ≠ cube z f B ∧
        probeLaw z f i B = probeLaw w g i B) :
    ∀ i, active (cube z f) i → z i = w i := by
  intro i hi
  obtain ⟨B, hb, hn, he⟩ := hp i hi
  rw [edge_survival z f i B hb hn, he, hc, ← edge_survival w g i B hb (by rwa [← hc])]

/-- `thm:adaptive` The cube and one detecting edge per active coordinate decide equality. -/
theorem adaptive_equivalence (z w : I → ℝ) (f g : Finset I → ℝ) :
    observation (diagonal z) f = observation (diagonal w) g ↔
    cube z f = cube w g ∧ ∀ i, active (cube z f) i →
      ∃ B, i ∉ B ∧ cube z f (insert i B) ≠ cube z f B ∧
        probeLaw z f i B = probeLaw w g i B := by
  constructor
  · intro h
    refine ⟨by unfold cube; rw [h], fun i hi => ?_⟩
    obtain ⟨B, hb, hn⟩ := hi
    exact ⟨B, hb, hn, by unfold probeLaw; rw [h]⟩
  · rintro ⟨hc, hp⟩
    exact diagonal_unique _ _ _ _ hc (probe_agreement _ _ _ _ hc hp)

/-- `thm:diagonal` Inactive coordinates can be omitted when testing fitted models. -/
theorem active_match (z w : I → ℝ) (f g : Finset I → ℝ) :
    observation (diagonal z) f = observation (diagonal w) g ↔
    cube z f = cube w g ∧ ∀ i, active (cube z f) i → z i = w i := by
  constructor
  · intro h
    obtain ⟨hc, hp⟩ := (adaptive_equivalence _ _ _ _).mp h
    exact ⟨hc, probe_agreement _ _ _ _ hc hp⟩
  · exact fun ⟨hc, he⟩ => diagonal_unique _ _ _ _ hc he

lemma recover_table (z : I → ℝ) (f : Finset I → ℝ)
    (hz : ∀ i, z i ≠ 1) (B : Finset I) :
    f B = ∑ S ∈ Bᶜ.powerset, contrast (cube z f) S / (∏ i ∈ S, (1 - z i)) := by
  have hp (S : Finset I) : (∏ i ∈ S, (1 - z i)) ≠ 0 :=
    prod_ne_zero_iff.mpr (fun i _ => sub_ne_zero.mpr (hz i).symm)
  calc
    _ = subsetSum (exchangeContrast f) Bᶜ := by
      unfold exchangeContrast
      rw [recover_response, compl_compl]
    _ = _ := sum_congr rfl (fun S _ => by rw [cube_contrast, mul_div_cancel_left₀ _ (hp S)])

/-- `thm:diagonal` Positive diagonal costs give the report table and each active rate. -/
theorem diagonal_recovery (z w : I → ℝ) (f g : Finset I → ℝ)
    (hz : ∀ i, z i ≠ 1) (hw : ∀ i, w i ≠ 1)
    (h : observation (diagonal z) f = observation (diagonal w) g) :
    f = g ∧ ∀ i, active (cube z f) i → z i = w i := by
  obtain ⟨hc, he⟩ := (active_match _ _ _ _).mp h
  refine ⟨?_, he⟩
  funext B
  rw [recover_table z f hz B, recover_table w g hw B, ← hc]
  refine sum_congr rfl fun S _ => ?_
  by_cases hs : contrast (cube z f) S = 0
  · rw [hs, zero_div, zero_div]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  rw [he i ((active_iff _ _).mpr ⟨S, hi, hs⟩)]

end Discordance.Proof
