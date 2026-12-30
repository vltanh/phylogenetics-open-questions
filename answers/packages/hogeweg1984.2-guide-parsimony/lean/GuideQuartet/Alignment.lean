module
public import GuideQuartet.Defs

public noncomputable section
namespace GuideQuartet
open Finset
open scoped BigOperators

private theorem left_injective {n : ℕ} (mat : Matching n) :
    Set.InjOn Prod.fst (mat.pairs : Set (Fin n × Fin n)) := by
  intro a ha b hb he
  exact Prod.ext he (mat.singleL a ha b hb he)

private theorem right_injective {n : ℕ} (mat : Matching n) :
    Set.InjOn Prod.snd (mat.pairs : Set (Fin n × Fin n)) := by
  intro a ha b hb he
  exact Prod.ext (mat.singleR a ha b hb he) he

private theorem matched_offset {n : ℕ} (mat : Matching n) (p : Fin n × Fin n)
    (hp : p ∈ mat.pairs) :
    p.1.val ≤ p.2.val + (n - mat.pairs.card) ∧
    p.2.val ≤ p.1.val + (n - mat.pairs.card) := by
  let L := mat.pairs.image Prod.fst
  let R := mat.pairs.image Prod.snd
  let earlier := mat.pairs.filter (fun q => q.1 < p.1)
  have hL : L.card = mat.pairs.card := card_image_of_injOn (left_injective mat)
  have hR : R.card = mat.pairs.card := card_image_of_injOn (right_injective mat)
  have leq : Finset.Iio p.1 ∩ L = earlier.image Prod.fst := by
    ext a
    simp only [L, earlier, mem_inter, Finset.mem_Iio, mem_image, mem_filter]
    constructor
    · rintro ⟨ha, q, hq, rfl⟩
      exact ⟨q, ⟨hq, ha⟩, rfl⟩
    · rintro ⟨q, ⟨hq, hq'⟩, rfl⟩
      exact ⟨hq', q, hq, rfl⟩
  have req : Finset.Iio p.2 ∩ R = earlier.image Prod.snd := by
    ext a
    simp only [R, earlier, mem_inter, Finset.mem_Iio, mem_image, mem_filter]
    constructor
    · rintro ⟨ha, q, hq, rfl⟩
      exact ⟨q, ⟨hq, (mat.ordered q hq p hp).2 ha⟩, rfl⟩
    · rintro ⟨q, ⟨hq, hq'⟩, rfl⟩
      exact ⟨(mat.ordered q hq p hp).1 hq', q, hq, rfl⟩
  have hcl : (Finset.Iio p.1 ∩ L).card = earlier.card :=
    leq ▸ card_image_of_injOn ((left_injective mat).mono fun _ h => (mem_filter.mp h).1)
  have hcr : (Finset.Iio p.2 ∩ R).card = earlier.card :=
    req ▸ card_image_of_injOn ((right_injective mat).mono fun _ h => (mem_filter.mp h).1)
  have partition_count (s : Finset (Fin n)) (a : Fin n) :
      (Finset.Iio a ∩ s).card ≤ a.val ∧
      a.val ≤ (Finset.Iio a ∩ s).card + (n - s.card) := by
    have hsub : Finset.Iio a ∩ s ⊆ Finset.Iio a := inter_subset_left
    have hle := card_le_card hsub
    have hmiss : Finset.Iio a \ (Finset.Iio a ∩ s) ⊆ univ \ s := by
      intro i hi
      simp only [mem_sdiff, mem_inter, mem_univ, true_and] at hi ⊢
      exact fun hs => hi.2 ⟨hi.1, hs⟩
    have hmissCard := card_le_card hmiss
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ_diff, Fintype.card_fin,
      Fin.card_Iio a] at hmissCard
    rw [Fin.card_Iio a] at hle
    omega
  have hl := partition_count L p.1
  have hr := partition_count R p.2
  rw [hcl, hL] at hl
  rw [hcr, hR] at hr
  omega

theorem guard_alignment (n : ℕ) (slots : Finset (Fin n)) (pay : Fin n → Fin n → ℚ)
    (hg : guarded slots pay) (mat : Matching n) (hgap : mat.pairs ≠ diagonal n)
    (penalty : ℚ) (hpenalty : 0 < penalty) :
    (∑ p ∈ mat.pairs, pay p.1 p.2) - penalty < ∑ i : Fin n, pay i i := by
  have hcard : mat.pairs.card ≤ n := by
    calc
      mat.pairs.card = (mat.pairs.image Prod.fst).card := (card_image_of_injOn (left_injective mat)).symm
      _ ≤ Fintype.card (Fin n) := card_le_univ _
      _ = n := Fintype.card_fin n
  by_cases hs : n - mat.pairs.card ≤ slots.card
  · have hpair : ∀ p ∈ mat.pairs, pay p.1 p.2 ≤ pay p.1 p.1 := by
      intro p hp
      by_cases hi : p.1 ∈ slots
      · by_cases hj : p.2 ∈ slots
        · have hoff := matched_offset mat p hp
          have he : p.1 = p.2 := by
            rcases lt_trichotomy p.1 p.2 with h | h | h
            · have hx := hg.1 p.1 hi p.2 hj h
              omega
            · exact h
            · have hx := hg.1 p.2 hj p.1 hi h
              omega
          rw [he]
        · rw [hg.2.2.2 p.1 p.2 (iff_of_true hi hj)]
          exact (hg.2.1 p.1 p.1).1
      · rw [hg.2.2.1 p.1 hi]
        exact (hg.2.1 p.1 p.2).2
    have hu : (∑ p ∈ mat.pairs, pay p.1 p.2) ≤ ∑ i : Fin n, pay i i := by
      calc
        _ ≤ ∑ p ∈ mat.pairs, pay p.1 p.1 := sum_le_sum hpair
        _ = ∑ p ∈ mat.pairs.image Prod.fst, pay p p :=
          (sum_image (f := fun i => pay i i) (left_injective mat)).symm
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => (hg.2.1 i i).1)
    linarith
  · have htop : (∑ p ∈ mat.pairs, pay p.1 p.2) ≤ (mat.pairs.card : ℚ) := by
      simpa using sum_le_sum (fun p (_ : p ∈ mat.pairs) => (hg.2.1 p.1 p.2).2)
    have hbottom : ((n - slots.card : ℕ) : ℚ) ≤ ∑ i : Fin n, pay i i := by
      calc
        _ = ∑ i ∈ univ \ slots, pay i i := by
          rw [sum_congr rfl (fun i hi => hg.2.2.1 i (mem_sdiff.mp hi).2), sum_const,
            nsmul_eq_mul, mul_one, card_univ_diff, Fintype.card_fin]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => (hg.2.1 i i).1)
    have hstrict : mat.pairs.card < n - slots.card := by omega
    have hstrictQ : (mat.pairs.card : ℚ) < ((n - slots.card : ℕ) : ℚ) := by
      exact_mod_cast hstrict
    linarith

end GuideQuartet
