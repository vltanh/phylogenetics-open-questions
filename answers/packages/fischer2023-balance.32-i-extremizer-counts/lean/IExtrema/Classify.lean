module

public import IExtrema.Witnesses
import all IExtrema.Defs
import all IExtrema.Bounds

public noncomputable section
namespace IExtrema

private def selected (corr : Bool) (t : Summary) : ℚ := if corr then t.corrected else t.score

private theorem selected_bounds {corr : Bool} {t : Summary} (h : scoreBounds t) :
    0 ≤ selected corr t ∧ selected corr t ≤ (t.eligible : ℚ) ∧
      (selected corr t = 0 ↔ t.score = 0) := by
  cases corr
  · exact ⟨h.1.trans h.2.1, h.2.2.1, Iff.rfl⟩
  · change 0 ≤ t.corrected ∧ t.corrected ≤ (t.eligible : ℚ) ∧ (t.corrected = 0 ↔ t.score = 0)
    refine ⟨h.1, h.2.1.trans h.2.2.1, ?_⟩
    constructor
    · intro hz
      linarith [h.2.2.2, h.1.trans h.2.1]
    · intro hz
      exact le_antisymm (hz ▸ h.2.1) h.1

private theorem mean_mem {n : ℕ} {t : Summary} (hn : 4 ≤ n) :
    t ∈ meanDomain n ↔ t ∈ shapes n ∧ 0 < t.eligible := by
  classical
  simp [meanDomain, show ¬n < 4 by omega]

private theorem positiveDenominator {n : ℕ} {t : Summary} (hn : 4 ≤ n)
    (ht : t ∈ meanDomain n) : 0 < (t.eligible : ℚ) := by
  exact_mod_cast ((mean_mem hn).mp ht).2

theorem total_minimizers (n : ℕ) (hn : 1 ≤ n) (corr : Bool) :
    (extremizers corr false false n).card = count .zero n := by
  classical
  have hnon {x : Summary} (hx : x ∈ shapes n) : 0 ≤ selected corr x :=
    (selected_bounds (shapesAt_score_bounds hx)).1
  have hw : selected corr (star n) = 0 :=
    (selected_bounds (shapesAt_score_bounds (star_mem hn))).2.2.mpr (star_scores n).2.1
  have he : extremizers corr false false n = (shapes n).filter (belongs .zero) := by
    ext t
    simp only [extremizers, Finset.mem_filter, Bool.false_eq_true, ite_false]
    constructor
    · rintro ⟨ht, hmin⟩
      refine ⟨ht, (selected_bounds (corr := corr) (shapesAt_score_bounds ht)).2.2.mp ?_⟩
      have h := hmin (star n) (star_mem hn)
      change selected corr t ≤ selected corr (star n) at h
      exact le_antisymm (hw ▸ h) (hnon ht)
    · rintro ⟨ht, hz⟩
      refine ⟨ht, fun u hu => ?_⟩
      change selected corr t ≤ selected corr u
      rw [(selected_bounds (corr := corr) (shapesAt_score_bounds ht)).2.2.mpr hz]
      exact hnon hu
  rw [he]
  rfl

theorem mean_minimizers (n : ℕ) (hn : 4 ≤ n) (corr : Bool) :
    (extremizers corr true false n).card = count .zero n - count .empty n := by
  classical
  obtain ⟨w, hw, hs, hc⟩ := mean_zero_witness hn
  have hwzero : statistic corr true w = 0 := by cases corr <;> simp [statistic, hs, hc]
  have hnon {x : Summary} (hx : x ∈ meanDomain n) : 0 ≤ statistic corr true x :=
    div_nonneg (selected_bounds (shapesAt_score_bounds ((mean_mem hn).mp hx).1)).1
      (positiveDenominator hn hx).le
  have hzero {t : Summary} (ht : t ∈ meanDomain n) :
      statistic corr true t = 0 ↔ t.score = 0 := by
    have hl := selected_bounds (corr := corr) (shapesAt_score_bounds ((mean_mem hn).mp ht).1)
    change selected corr t / t.eligible = 0 ↔ t.score = 0
    simpa [div_eq_zero_iff, (positiveDenominator hn ht).ne'] using hl.2.2
  have hsub : (shapes n).filter (belongs .empty) ⊆ (shapes n).filter (belongs .zero) := by
    intro t ht
    obtain ⟨hm, hnzero⟩ := Finset.mem_filter.mp ht
    have h := shapesAt_score_bounds hm
    change t.eligible = 0 at hnzero
    have hi := h.2.2.1
    have hz : t.score = 0 := by
      rw [hnzero, Nat.cast_zero] at hi
      exact le_antisymm hi (h.1.trans h.2.1)
    exact Finset.mem_filter.mpr ⟨hm,hz⟩
  have he : extremizers corr true false n =
      (shapes n).filter (belongs .zero) \ (shapes n).filter (belongs .empty) := by
    ext t
    simp only [extremizers, Finset.mem_filter, Bool.false_eq_true, ite_true,
      ite_false, Finset.mem_sdiff, belongs]
    constructor
    · rintro ⟨ht, hmin⟩
      obtain ⟨hm, hp⟩ := (mean_mem hn).mp ht
      have h := hmin w hw
      rw [hwzero] at h
      exact ⟨⟨hm, (hzero ht).mp (le_antisymm h (hnon ht))⟩, fun hh => (Nat.ne_of_gt hp) hh.2⟩
    · rintro ⟨⟨ht,hz⟩,he⟩
      have ht' := (mean_mem hn).mpr ⟨ht, Nat.pos_of_ne_zero (fun hh => he ⟨ht,hh⟩)⟩
      refine ⟨ht',fun u hu => ?_⟩
      rw [(hzero ht').mpr hz]
      exact hnon hu
  rw [he, Finset.card_sdiff_of_subset hsub]
  rfl

private theorem mean_max_count_when (n : ℕ) (hn : 4 ≤ n) (corr : Bool) (F : Family)
    (hF : ∀ t, belongs F t ↔ selected corr t = (t.eligible : ℚ))
    (hW : ∃ t ∈ meanDomain n, selected corr t = (t.eligible : ℚ)) :
    (extremizers corr true true n).card = count F n - count .empty n := by
  classical
  obtain ⟨w, hw, hs⟩ := hW
  have hwone : statistic corr true w = 1 := by
    change selected corr w / w.eligible = 1
    rw [hs, div_self (positiveDenominator hn hw).ne']
  have hle {x : Summary} (hx : x ∈ meanDomain n) : statistic corr true x ≤ 1 :=
    div_le_one_of_le₀ (selected_bounds (shapesAt_score_bounds ((mean_mem hn).mp hx).1)).2.1
      (positiveDenominator hn hx).le
  have hone {t : Summary} (ht : t ∈ meanDomain n) :
      statistic corr true t = 1 ↔ selected corr t = (t.eligible : ℚ) := by
    change selected corr t / t.eligible = 1 ↔ selected corr t = (t.eligible : ℚ)
    rw [div_eq_iff (positiveDenominator hn ht).ne', one_mul]
  have hsub : (shapes n).filter (belongs .empty) ⊆ (shapes n).filter (belongs F) := by
    intro t ht
    obtain ⟨hm, hz⟩ := Finset.mem_filter.mp ht
    have h := selected_bounds (corr := corr) (shapesAt_score_bounds hm)
    change t.eligible = 0 at hz
    have hs := le_antisymm h.2.1 (by rw [hz, Nat.cast_zero]; exact h.1)
    exact Finset.mem_filter.mpr ⟨hm, (hF t).mpr hs⟩
  have he : extremizers corr true true n =
      (shapes n).filter (belongs F) \ (shapes n).filter (belongs .empty) := by
    ext t
    simp only [extremizers, Finset.mem_filter, ite_true, Finset.mem_sdiff, hF]
    change (t ∈ meanDomain n ∧ ∀ u ∈ meanDomain n, statistic corr true u ≤ statistic corr true t) ↔
      (t ∈ shapes n ∧ selected corr t = (t.eligible : ℚ)) ∧ ¬(t ∈ shapes n ∧ t.eligible = 0)
    constructor
    · rintro ⟨ht, hmax⟩
      obtain ⟨hm, hp⟩ := (mean_mem hn).mp ht
      have h := hmax w hw
      rw [hwone] at h
      exact ⟨⟨hm, (hone ht).mp (le_antisymm (hle ht) h)⟩, fun hh => (Nat.ne_of_gt hp) hh.2⟩
    · rintro ⟨⟨ht,hz⟩,he⟩
      have ht' := (mean_mem hn).mpr ⟨ht, Nat.pos_of_ne_zero (fun hh => he ⟨ht,hh⟩)⟩
      refine ⟨ht',fun u hu => ?_⟩
      rw [(hone ht').mpr hz]
      exact hle hu
  rw [he, Finset.card_sdiff_of_subset hsub]
  rfl

theorem mean_maximizers (n : ℕ) (hn : 4 ≤ n) :
    (extremizers false true true n).card = count .one n - count .empty n :=
  mean_max_count_when n hn false .one (fun _ => Iff.rfl) (mean_one_witness hn)

theorem corrected_maximizers (n : ℕ) (hn : n = 5 ∨ 7 ≤ n) :
    (extremizers true true true n).card = count .oddOne n - count .empty n :=
  mean_max_count_when n (by omega) true .oddOne (fun _ => Iff.rfl) (corrected_mean_one_witness hn)


end IExtrema
