module

public import StarMoments.PositiveDefs
public import StarMoments.Faces
public import StarMoments.Irredundant
public import StarMoments.OutsideTables

@[expose] public section

noncomputable section
open scoped Classical BigOperators
namespace StarMoments

variable {n : ℕ}

private theorem monochromatic_channel (S : Subsets n) (z : Site n) (b : Bool)
    (hb : ∀ i ∈ S, z i = b) :
    channel (endpoint S) b z = (2:ℝ)^S.card / 2^n := by
  have ht (i) : (1 + realSign b * endpoint S i * realSign (z i)) / 2 =
      (if i ∈ S then (2 : ℝ) else 1) / 2 := by
    by_cases hi : i ∈ S
    · rw [hb i hi]
      simp [endpoint, hi, realSign_sq]
    · simp [endpoint, hi]
  simp only [channel, ht, Finset.prod_div_distrib]
  simp

private theorem mixed_channel (S : Subsets n) (z : Site n) (b : Bool)
    (hb : ¬ ∀ i ∈ S, z i = b) : channel (endpoint S) b z = 0 := by
  push Not at hb
  obtain ⟨i, hi, h⟩ := hb
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  cases b <;> cases hz : z i <;> simp [endpoint, hi, hz, realSign] at *

/-- `lem:monochrome` At a monochromatic endpoint the specified pattern has probability at least the uniform mass. -/
theorem monochromatic_weight (z : Site n) (S : Subsets n) (hm : monochromatic z S) :
    1 / (2:ℝ)^n ≤ starTable (endpoint S) z := by
  by_cases hs : S = ∅
  · rw [hs, empty_value]
  obtain ⟨i, hi⟩ := Finset.ne_empty_iff_nonempty.mp hs
  obtain ⟨b,hb⟩ := hm
  have he : ¬ ∀ j ∈ S, z j = !b := by
    intro h
    have h' := (hb i hi).symm.trans (h i hi)
    cases b <;> simp at h'
  have hp : (2:ℝ) ≤ 2^S.card :=
    by
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
        (show 1 ≤ S.card from Finset.card_pos.mpr ⟨i,hi⟩)
  have h0 := div_le_div_of_nonneg_right hp (show (0:ℝ) ≤ 2^n by positivity)
  have hh : (1 / (2:ℝ)^n) + 1 / 2^n = 2 / 2^n := by ring
  have hc := mixed_channel S z (!b) he
  have ha := monochromatic_channel S z b hb
  cases b <;> simp only [Bool.not_false, Bool.not_true] at hc <;>
    unfold starTable <;> rw [hc,ha] <;> linarith

/-- `lem:monochrome` The endpoint gives positive probability to a pattern precisely when the active leaves agree. -/
theorem site_support (z : Site n) (S : Subsets n) :
    0 < starTable (endpoint S) z ↔ monochromatic z S := by
  refine ⟨?_, fun h => lt_of_lt_of_le (by positivity) (monochromatic_weight z S h)⟩
  intro h
  by_contra hn
  have hz (b : Bool) := mixed_channel S z b (fun hb => hn ⟨b,hb⟩)
  simp [starTable,hz] at h

private def evaluation (z : Site n) (A : Subsets n) := character A z / (2:ℝ)^n

private theorem evaluate_site (z : Site n) (t : Table n) :
    pair (evaluation z) (fourier t) = t z := by
  rw [← reconstruct t z]
  simp only [pair,evaluation,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro A _
  ring

private theorem endpoint_eval (z : Site n) (S : Subsets n) :
    values (evaluation z) S = starTable (endpoint S) z := by
  rw [values, ← endpoint_transform, evaluate_site]

theorem site_total_positive (z : Site n) : 0 < ∑ S, starTable (endpoint S) z :=
  Finset.sum_pos' (fun S _ => (site_law (endpoint_parameter S)).1 z)
    ⟨∅,Finset.mem_univ _, by rw [empty_value]; positivity⟩

theorem site_row_support (z : Site n) (S : Subsets n) :
    S ∈ active (siteRow z) ↔ monochromatic z S := by
  rw [active_mem, siteRow, ← site_support]
  exact div_pos_iff_of_pos_right (site_total_positive z)

theorem site_row_balanced (z : Site n) : balanced ((oddList n).map column) (siteRow z) := by
  have ht := site_total_positive z
  refine ⟨fun S => div_nonneg ((site_law (endpoint_parameter S)).1 z) ht.le, ?_, ?_⟩
  · unfold siteRow
    rw [← Finset.sum_div, div_self ht.ne']
  intro g hg
  obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hg
  simp only [oddList, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] at hA
  have he : pair (siteRow z) (column A) =
      pair (values (evaluation z)) (column A) / (∑ U, starTable (endpoint U) z) := by
    simp only [pair, siteRow, endpoint_eval, Finset.sum_div, div_mul_eq_mul_div]
  rw [he, values_balance _ _ hA, zero_div]

private theorem singleton_balance {q : Profile n}
    (hq : balanced ((oddList n).map column) q) (i : Fin n) : q {i} = q ∅ := by
  have h := ((balanced_odd q).mp hq).2.2 ({i} : Subsets n) (by simp)
  change (∑ S ∈ (insert i (∅ : Subsets n)).powerset, phase S * q S) = 0 at h
  rw [Finset.sum_powerset_insert (by simp)] at h
  simp [phase] at h
  linarith

private theorem mixed_subset_zero {z : Site n} {q : Profile n}
    (hq : balanced ((oddList n).map column) q)
    (hs : active q ⊆ active (siteRow z)) {S : Subsets n} (h : ¬ monochromatic z S) :
    q S = 0 :=
  le_antisymm (le_of_not_gt (fun hq' =>
    h ((site_row_support _ _).mp (hs (active_mem.mpr hq'))))) (hq.1 _)

private theorem color_balance {z : Site n} (hz : nonconstantSite z)
    {q : Profile n} (hq : balanced ((oddList n).map column) q)
    (hs : active q ⊆ active (siteRow z)) {A : Subsets n} (ha : monochromatic z A) :
    (∑ S ∈ A.powerset, phase S * q S) = if Even A.card then q ∅ else 0 := by
  have hodd := ((balanced_odd q).mp hq).2.2
  split
  next he =>
    obtain ⟨b,hb⟩ := ha
    have hi : ∃ i, z i ≠ b := by
      by_contra! h
      obtain ⟨j,k,hjk⟩ := hz
      exact hjk ((h j).trans (h k).symm)
    obtain ⟨i,hi⟩ := hi
    have hn : i ∉ A := fun h => hi (hb i h)
    have he' : ¬ Even (insert i A).card := by
      rw [Finset.card_insert_of_notMem hn]
      rw [Nat.even_iff] at he ⊢
      omega
    have h := hodd (insert i A) he'
    rw [Finset.sum_powerset_insert hn] at h
    have htail : (∑ S ∈ A.powerset, phase (insert i S) * q (insert i S)) = -q ∅ := by
      rw [Finset.sum_eq_single_of_mem (∅ : Subsets n) (by simp)]
      · simp [phase, singleton_balance hq i]
      intro S hS hne
      obtain ⟨j,hj⟩ := Finset.ne_empty_iff_nonempty.mp hne
      have hm : ¬ monochromatic z (insert i S) := by
        rintro ⟨b',hb'⟩
        have hi' := hb' i (Finset.mem_insert_self _ _)
        have hj' := hb' j (Finset.mem_insert_of_mem hj)
        exact hi (hi'.trans (hj'.symm.trans (hb j (Finset.mem_powerset.mp hS hj))))
      rw [mixed_subset_zero hq hs hm, mul_zero]
    rw [htail] at h
    exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h)
  next h => exact hodd _ h

/-- `thm:auto` Among balanced rows a nonconstant pattern determines the unique row supported on its monochromatic subsets. -/
theorem site_row_unique {z : Site n} (hz : nonconstantSite z)
    {q : Profile n} (hq : balanced ((oddList n).map column) q)
    (hs : active q ⊆ active (siteRow z)) : q = siteRow z := by
  let r := siteRow z
  have hr : balanced ((oddList n).map column) r := site_row_balanced z
  have he (A : Subsets n) : q A * r ∅ = r A * q ∅ := by
    induction A using Finset.strongInductionOn with
    | _ A ih =>
      by_cases hm : monochromatic z A
      · have hd : (∑ S ∈ A.powerset, phase S * (q S * r ∅ - r S * q ∅)) = 0 := by
          simp only [mul_sub, ← mul_assoc, Finset.sum_sub_distrib, ← Finset.sum_mul]
          rw [color_balance hz hq hs hm, color_balance hz hr (Finset.Subset.refl _) hm]
          split <;> ring
        rw [Finset.sum_eq_single_of_mem A (by simp)] at hd
        · exact sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left
            (by unfold phase; exact pow_ne_zero _ (by norm_num)))
        intro S hS hne
        have hlt := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hS,hne⟩
        rw [ih S hlt, sub_self, mul_zero]
      rw [mixed_subset_zero hq hs hm, mixed_subset_zero hr (Finset.Subset.refl _) hm,
        zero_mul, zero_mul]
  have hr0 : 0 < r ∅ :=
    active_mem.mp ((site_row_support z _).mpr ⟨false,by simp⟩)
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun A _ => he A)
  rw [← Finset.sum_mul, ← Finset.sum_mul, hq.2.1, hr.2.1, one_mul, one_mul] at hsum
  funext A
  exact mul_right_cancel₀ hr0.ne' ((he A).trans (congrArg (r A * ·) hsum.symm))

/-- `thm:auto` Every nonconstant pattern gives a facet. -/
theorem site_row_mem (z : Site n) (hz : nonconstantSite z) : siteRow z ∈ fullRows n :=
  ((rows_spec _).1 _).mpr ⟨site_row_balanced z, fun _ => site_row_unique hz⟩

/-- `thm:auto` A row is automatic precisely when it is the normalized endpoint evaluation at a nonconstant pattern. -/
theorem automatic_rows_iff (hn : 3 ≤ n) (p : Profile n) :
    p ∈ automaticRows n ↔ ∃ z : Site n, nonconstantSite z ∧ p = siteRow z := by
  rw [automaticRows, Finset.mem_sdiff, positiveRows, Finset.mem_filter]
  constructor
  · rintro ⟨hp, ha⟩
    have he : elementary ((oddList n).map column) p := ((rows_spec _).1 _).mp hp
    have h : ¬ ∀ z, ∃ S, p S = 0 ∧ monochromatic z S := fun h => ha ⟨hp,h⟩
    push Not at h
    obtain ⟨z,hz⟩ := h
    have hz' : active (siteRow z) ⊆ active p := by
      intro S hS
      apply active_mem.mpr
      exact (he.1.1 S).lt_of_ne (fun hh => hz S hh.symm ((site_row_support z S).mp hS))
    refine ⟨z,?_,(he.2 _ (site_row_balanced z) hz').symm⟩
    by_contra hh
    unfold nonconstantSite at hh
    push Not at hh
    obtain ⟨r,hr⟩ := other_row hn hp
    obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hr
    have hs : active r ⊆ active p := by
      intro S _
      exact hz' ((site_row_support _ _).mpr ⟨z ⟨0, by omega⟩,fun i _ => hh _ _⟩)
    exact hne (he.2 r ((full_rows_iff _).mp hmem).1 hs)
  · rintro ⟨z,hz,rfl⟩
    refine ⟨site_row_mem z hz,?_⟩
    rintro ⟨_,hh⟩
    obtain ⟨S,he,hm⟩ := hh z
    exact (active_mem.mp ((site_row_support _ _).mpr hm)).ne' he

/-- `thm:auto` On normalized Fourier profiles the score of this facet is a positive multiple of the pattern probability. -/
theorem automatic_site_score (z : Site n) (hz : nonconstantSite z) (t : Table n)
    (ht : normalized (fourier t)) :
    (∑ S, starTable (endpoint S) z) * score (siteRow z) (fourier t) = t z := by
  rw [← evaluate_site z t, ← endpoint_inverse ht.2, ← values_pair,
    score_endpoints (site_row_mem _ hz)]
  simp only [pair, Finset.mul_sum, endpoint_eval]
  apply Finset.sum_congr rfl
  intro S _
  rw [← mul_assoc, siteRow, mul_div_cancel₀ _ (site_total_positive z).ne']

private def splitSite (A : Subsets n) : Site n := fun i => decide (i ∈ A)

private theorem split_recovery (A : Subsets n) {i : Fin n} (hi : i ∉ A) (j : Fin n) :
    {i,j} ∈ active (siteRow (splitSite A)) ↔ j ∉ A := by
  rw [site_row_support]
  constructor
  · rintro ⟨b,hb⟩
    have h := (hb i (by simp)).trans (hb j (by simp)).symm
    simpa [splitSite,hi] using h
  · intro hj
    refine ⟨false,?_⟩
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> simp [splitSite,hi,hj]

private theorem split_representation (i : Fin n) (z : Site n) (hz : nonconstantSite z) :
    ∃ A ∈ ((Finset.univ.erase i).powerset.erase ∅), siteRow (splitSite A) = siteRow z := by
  let A := Finset.univ.filter (fun j => z j ≠ z i)
  have ha (j) : j ∈ A ↔ z j ≠ z i := by simp [A]
  have hn : A ≠ ∅ := by
    obtain ⟨j,k,hjk⟩ := hz
    apply Finset.ne_empty_iff_nonempty.mpr
    by_cases h : z j = z i
    · exact ⟨k,(ha k).mpr (fun he => hjk (h.trans he.symm))⟩
    · exact ⟨j,(ha j).mpr h⟩
  refine ⟨A, Finset.mem_erase.mpr ⟨hn,Finset.mem_powerset.mpr ?_⟩,?_⟩
  · intro j hj
    exact Finset.mem_erase.mpr ⟨fun he => (ha j).mp hj (congrArg z he), Finset.mem_univ _⟩
  apply site_row_unique hz (site_row_balanced _)
  intro S hS
  obtain ⟨b,hb⟩ := (site_row_support _ _).mp hS
  apply (site_row_support _ _).mpr
  cases b with
  | false =>
    refine ⟨z i, fun j hj => ?_⟩
    simpa [splitSite,ha] using hb j hj
  | true =>
    refine ⟨!(z i), fun j hj => Bool.eq_not_of_ne ?_⟩
    simpa [splitSite,ha] using hb j hj

/-- `thm:auto` The automatic facets correspond to nonconstant patterns modulo global sign reversal. -/
theorem automatic_rows_card (hn : 3 ≤ n) :
    (automaticRows n).card = 2^(n-1) - 1 := by
  let i : Fin n := ⟨0, by omega⟩
  let R := (Finset.univ.erase i).powerset.erase ∅
  let f := fun A : Subsets n => siteRow (splitSite A)
  have hR (A) (h : A ∈ R) : i ∉ A := by
    have hs := Finset.mem_powerset.mp (Finset.mem_erase.mp h).2
    exact fun hi => (Finset.mem_erase.mp (hs hi)).1 rfl
  have he : R.image f = automaticRows n := by
    ext p
    rw [Finset.mem_image,automatic_rows_iff hn]
    constructor
    · rintro ⟨A,hA,rfl⟩
      obtain ⟨j,hj⟩ := Finset.ne_empty_iff_nonempty.mp (Finset.mem_erase.mp hA).1
      exact ⟨splitSite A,⟨i,j,by simp [splitSite,hj,hR A hA]⟩,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact split_representation i z hz
  have hi : Set.InjOn f ↑R := by
    intro A hA B hB hab
    ext j
    have hh := split_recovery A (hR A hA) j
    change siteRow (splitSite A) = siteRow (splitSite B) at hab
    rw [hab, split_recovery B (hR B hB) j] at hh
    exact not_iff_not.mp hh.symm
  rw [← he, Finset.card_image_iff.mpr hi]
  unfold R
  rw [Finset.card_erase_of_mem (by simp), Finset.card_powerset,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

/-- `thm:auto` Removing the automatic facets leaves the rows needed on positive symmetric tables. -/
theorem positive_rows_card (hn : 3 ≤ n) :
    (positiveRows n).card + (2^(n-1) - 1) = (fullRows n).card := by
  rw [← automatic_rows_card hn, add_comm]
  exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)

end StarMoments
