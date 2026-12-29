module
public import DecodingAttribution.Defs

@[expose] public noncomputable section

namespace DecodingAttribution

private lemma sumRecall {m : ℕ} (draws : List (Alignment m)) (R : Alignment m) :
    (draws.map fun A => «recall» A R).sum =
      (∑ e ∈ pairs R, (draws.map fun A => if e ∈ pairs A then (1 : ℚ) else 0).sum) /
        (pairs R).card := by
  induction draws with
  | nil => simp
  | cons A draws ih =>
    simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib, add_div]
    congr 1
    rw [Finset.sum_boole]
    have h : ((pairs R).filter fun e => e ∈ pairs A) = pairs A ∩ pairs R := by
      ext e
      simp [and_comm]
    rw [h]
    rfl

theorem recall_mean_frequency {m : ℕ} (draws : List (Alignment m)) (R : Alignment m)
    (hDraws : draws ≠ []) (hR : (pairs R).Nonempty) :
    mean (draws.map fun A => «recall» A R) =
      (∑ e ∈ pairs R, pairFrequency draws e) / (pairs R).card := by
  unfold mean pairFrequency
  simp only [mean, List.length_map, sumRecall]
  rw [← Finset.sum_div]
  have h₁ : (draws.length : ℚ) ≠ 0 := by exact_mod_cast (List.length_pos_iff.mpr hDraws).ne'
  have h₂ : ((pairs R).card : ℚ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hR).ne'
  field_simp


theorem same_draw_decomposition {m : ℕ} (draws : List (Alignment m)) (B R : Alignment m)
    (hDraws : draws ≠ []) (hR : (pairs R).Nonempty) (hColumns : R ≠ []) :
    (1 - «recall» B R =
      (1 - mean (draws.map fun A => «recall» A R)) +
        (mean (draws.map fun A => «recall» A R) - «recall» B R)) ∧
    (expansion B R - 1 =
      (mean (draws.map fun A => (A.length : ℚ)) / R.length - 1) +
        ((B.length : ℚ) - mean (draws.map fun A => (A.length : ℚ))) / R.length) := by
  constructor
  · rw [recall_mean_frequency draws R hDraws hR]
    ring
  · unfold expansion
    have h : (R.length : ℚ) ≠ 0 := by exact_mod_cast (List.length_pos_iff.mpr hColumns).ne'
    field_simp
    ring

theorem signed_recall {m : ℕ} (draws : List (Alignment m)) (B R : Alignment m)
    (hDraws : draws ≠ []) (hR : (pairs R).Nonempty) :
    mean (draws.map fun A => «recall» A R) - «recall» B R =
      ((∑ e ∈ misses B R, pairFrequency draws e) -
        ∑ e ∈ pairs R ∩ pairs B, (1 - pairFrequency draws e)) / (pairs R).card := by
  rw [recall_mean_frequency draws R hDraws hR, «recall», Finset.inter_comm (pairs B),
    ← sub_div, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h : Disjoint (pairs R \ pairs B) (pairs R ∩ pairs B) := by
    exact Finset.disjoint_sdiff.symm.mono_right Finset.inter_subset_right
  have ht := Finset.sum_union (f := pairFrequency draws) h
  rw [Finset.sdiff_union_inter] at ht
  rw [ht, misses]
  ring

end DecodingAttribution
