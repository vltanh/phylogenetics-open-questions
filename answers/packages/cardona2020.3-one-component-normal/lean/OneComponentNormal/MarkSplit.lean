module

public import OneComponentNormal.Recurrence
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

namespace OneComponentNormal.Core

open scoped BigOperators

/-- A single-mark split and a three-way split of double marks. -/
def markCodes (S D : Finset ℕ) : Finset (Finset ℕ × (Finset ℕ × Finset ℕ)) :=
  S.powerset ×ˢ D.powerset.biUnion (fun L => (D \ L).powerset.image (fun R => (L, R)))

def encodeMarks (D : Finset ℕ) (p : Finset ℕ × (Finset ℕ × Finset ℕ)) : Multiset ℕ :=
  p.1.val + p.2.1.val + p.2.1.val + ((D \ p.2.1) \ p.2.2).val

def decodeMarks (S D : Finset ℕ) (B : Multiset ℕ) : Finset ℕ × (Finset ℕ × Finset ℕ) :=
  (S.filter (fun x => B.count x = 1),
    D.filter (fun x => B.count x = 2), D.filter (fun x => B.count x = 0))

@[simp] theorem mem_markCodes (S D : Finset ℕ) (p : Finset ℕ × (Finset ℕ × Finset ℕ)) :
    p ∈ markCodes S D ↔ p.1 ⊆ S ∧ p.2.1 ⊆ D ∧ p.2.2 ⊆ D \ p.2.1 := by
  rcases p with ⟨A, L, R⟩
  simp [markCodes]

theorem count_encodeMarks (S D : Finset ℕ) (hSD : Disjoint S D)
    (p : Finset ℕ × (Finset ℕ × Finset ℕ)) (hp : p ∈ markCodes S D) (x : ℕ) :
    (encodeMarks D p).count x =
      if x ∈ p.1 then 1 else if x ∈ p.2.1 then 2 else if x ∈ p.2.2 then 0 else if x ∈ D then 1 else 0 := by
  rcases (mem_markCodes S D p).mp hp with ⟨hA, hL, hR⟩
  have hAD : x ∈ p.1 → x ∉ D := fun h => Finset.disjoint_left.mp hSD (hA h)
  have hLD : x ∈ p.2.1 → x ∈ D := fun h => hL h
  have hRD : x ∈ p.2.2 → x ∈ D := fun h => (Finset.mem_sdiff.mp (hR h)).1
  have hRL : x ∈ p.2.2 → x ∉ p.2.1 := fun h => (Finset.mem_sdiff.mp (hR h)).2
  simp only [encodeMarks, Multiset.count_add, Multiset.count_eq_of_nodup (Finset.nodup _),
    Finset.mem_val, Finset.mem_sdiff]
  split_ifs <;> simp_all

theorem encodeMarks_le (S D : Finset ℕ) (hSD : Disjoint S D)
    (p : Finset ℕ × (Finset ℕ × Finset ℕ)) (hp : p ∈ markCodes S D) :
    encodeMarks D p ≤ S.val + D.val + D.val := by
  apply Multiset.le_iff_count.mpr
  intro x
  rw [count_encodeMarks S D hSD p hp x]
  rcases (mem_markCodes S D p).mp hp with ⟨hA, hL, hR⟩
  have hAS : x ∈ p.1 → x ∈ S := fun h => hA h
  have hAD : x ∈ p.1 → x ∉ D := fun h => Finset.disjoint_left.mp hSD (hA h)
  have hLD : x ∈ p.2.1 → x ∈ D := fun h => hL h
  simp only [Multiset.count_add, Multiset.count_eq_of_nodup (Finset.nodup _), Finset.mem_val]
  split_ifs <;> simp_all

theorem decode_encodeMarks (S D : Finset ℕ) (hSD : Disjoint S D)
    (p : Finset ℕ × (Finset ℕ × Finset ℕ)) (hp : p ∈ markCodes S D) :
    decodeMarks S D (encodeMarks D p) = p := by
  rcases (mem_markCodes S D p).mp hp with ⟨hA, hL, hR⟩
  apply Prod.ext
  · ext x
    have hAS : x ∈ p.1 → x ∈ S := fun h => hA h
    have hSDx : x ∈ S → x ∉ D := fun h => Finset.disjoint_left.mp hSD h
    have hLD : x ∈ p.2.1 → x ∈ D := fun h => hL h
    have hRD : x ∈ p.2.2 → x ∈ D := fun h => (Finset.mem_sdiff.mp (hR h)).1
    simp only [decodeMarks, Finset.mem_filter, count_encodeMarks S D hSD p hp x]
    split_ifs <;> simp_all
  · apply Prod.ext <;> ext x
    · have hAD : x ∈ p.1 → x ∉ D := fun h => Finset.disjoint_left.mp hSD (hA h)
      have hLD : x ∈ p.2.1 → x ∈ D := fun h => hL h
      have hRL : x ∈ p.2.2 → x ∉ p.2.1 := fun h => (Finset.mem_sdiff.mp (hR h)).2
      simp only [decodeMarks, Finset.mem_filter, count_encodeMarks S D hSD p hp x]
      split_ifs <;> simp_all
    · have hAD : x ∈ p.1 → x ∉ D := fun h => Finset.disjoint_left.mp hSD (hA h)
      have hLD : x ∈ p.2.1 → x ∈ D := fun h => hL h
      have hRD : x ∈ p.2.2 → x ∈ D := fun h => (Finset.mem_sdiff.mp (hR h)).1
      have hRL : x ∈ p.2.2 → x ∉ p.2.1 := fun h => (Finset.mem_sdiff.mp (hR h)).2
      simp only [decodeMarks, Finset.mem_filter, count_encodeMarks S D hSD p hp x]
      split_ifs <;> simp_all

theorem decodeMarks_mem (S D : Finset ℕ) (B : Multiset ℕ) :
    decodeMarks S D B ∈ markCodes S D := by
  rw [mem_markCodes]
  refine ⟨Finset.filter_subset _ _, Finset.filter_subset _ _, ?_⟩
  intro x hx
  simp only [decodeMarks, Finset.mem_filter, Finset.mem_sdiff] at hx ⊢
  exact ⟨hx.1, by omega⟩

theorem encode_decodeMarks (S D : Finset ℕ) (hSD : Disjoint S D)
    (B : Multiset ℕ) (hB : B ≤ S.val + D.val + D.val) :
    encodeMarks D (decodeMarks S D B) = B := by
  apply Multiset.ext.mpr
  intro x
  have hc := (Multiset.le_iff_count.mp hB) x
  have hSDx : x ∈ S → x ∉ D := fun h => Finset.disjoint_left.mp hSD h
  simp only [Multiset.count_add, Multiset.count_eq_of_nodup (Finset.nodup _), Finset.mem_val] at hc
  simp only [encodeMarks, decodeMarks, Multiset.count_add,
    Multiset.count_eq_of_nodup (Finset.nodup _), Finset.mem_val, Finset.mem_filter, Finset.mem_sdiff]
  split_ifs at hc ⊢ <;> simp_all <;> try omega
  have hp : 0 < B.count x := Multiset.count_pos.mpr (by assumption)
  omega

/-- Mark submultisets correspond bijectively to the three possible locations of each double mark. -/
theorem markSplits_eq_image_codes (S D : Finset ℕ) (hSD : Disjoint S D) :
    markSplits (S.val + D.val + D.val) = (markCodes S D).image (encodeMarks D) := by
  ext B
  simp only [mem_markSplits, Finset.mem_image]
  constructor
  · intro hB
    exact ⟨decodeMarks S D B, decodeMarks_mem S D B, encode_decodeMarks S D hSD B hB⟩
  · rintro ⟨p, hp, rfl⟩
    exact encodeMarks_le S D hSD p hp

/-- Reindex every weighted sum by the explicit mark-location bijection. -/
theorem sum_markSplits_encode (S D : Finset ℕ) (hSD : Disjoint S D)
    (f : Multiset ℕ → ℕ) :
    ∑ B ∈ markSplits (S.val + D.val + D.val), f B =
      ∑ p ∈ markCodes S D, f (encodeMarks D p) := by
  rw [markSplits_eq_image_codes S D hSD]
  apply Finset.sum_image
  intro p hp q hq he
  have h := congrArg (decodeMarks S D) he
  simpa [decode_encodeMarks S D hSD p hp, decode_encodeMarks S D hSD q hq] using h

theorem sum_markCodes (S D : Finset ℕ)
    (f : Finset ℕ × (Finset ℕ × Finset ℕ) → ℕ) :
    ∑ p ∈ markCodes S D, f p =
      ∑ A ∈ S.powerset, ∑ L ∈ D.powerset, ∑ R ∈ (D \ L).powerset, f (A, L, R) := by
  unfold markCodes
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro A hA
  rw [Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro L hL
    apply Finset.sum_image
    intro R _ R' _ h
    exact (Prod.mk.inj h).2
  · intro L _ L' _ hLL
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨R, _, hr⟩ := Finset.mem_image.mp hp
    obtain ⟨R', _, hr'⟩ := Finset.mem_image.mp hq
    exact hLL (Prod.mk.inj (hr.trans hr'.symm)).1

/-- Collapse weighted mark-location sums to three binomial factors. -/
theorem sum_markCodes_apply_card (S D : Finset ℕ) (f : ℕ → ℕ → ℕ → ℕ) :
    ∑ p ∈ markCodes S D, f p.1.card p.2.1.card p.2.2.card =
      ∑ b ∈ Finset.range (S.card + 1), S.card.choose b *
        (∑ l ∈ Finset.range (D.card + 1), D.card.choose l *
          (∑ r ∈ Finset.range (D.card - l + 1), (D.card - l).choose r * f b l r)) := by
  rw [sum_markCodes]
  have hr : ∀ (A : Finset ℕ), ∀ L ∈ D.powerset,
      (∑ R ∈ (D \ L).powerset, f A.card L.card R.card) =
        ∑ r ∈ Finset.range (D.card - L.card + 1),
          (D.card - L.card).choose r * f A.card L.card r := by
    intro A L hL
    simpa only [nsmul_eq_mul, Nat.cast_id, Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hL)] using
      (Finset.sum_powerset_apply_card (f A.card L.card) (x := D \ L))
  have hl : ∀ (A : Finset ℕ),
      (∑ L ∈ D.powerset, ∑ R ∈ (D \ L).powerset, f A.card L.card R.card) =
        ∑ l ∈ Finset.range (D.card + 1), D.card.choose l *
          (∑ r ∈ Finset.range (D.card - l + 1), (D.card - l).choose r * f A.card l r) := by
    intro A
    calc
      _ = ∑ L ∈ D.powerset, ∑ r ∈ Finset.range (D.card - L.card + 1),
          (D.card - L.card).choose r * f A.card L.card r :=
        Finset.sum_congr rfl (hr A)
      _ = _ := by
        simpa only [nsmul_eq_mul, Nat.cast_id] using
          (Finset.sum_powerset_apply_card (fun l => ∑ r ∈ Finset.range (D.card - l + 1),
            (D.card - l).choose r * f A.card l r) (x := D))
  calc
    _ = ∑ A ∈ S.powerset, ∑ l ∈ Finset.range (D.card + 1), D.card.choose l *
        (∑ r ∈ Finset.range (D.card - l + 1), (D.card - l).choose r * f A.card l r) :=
      Finset.sum_congr rfl (fun A _ => hl A)
    _ = _ := by
      simpa only [nsmul_eq_mul, Nat.cast_id] using
        (Finset.sum_powerset_apply_card (fun b => ∑ l ∈ Finset.range (D.card + 1),
          D.card.choose l * (∑ r ∈ Finset.range (D.card - l + 1),
            (D.card - l).choose r * f b l r)) (x := S))

end OneComponentNormal.Core
