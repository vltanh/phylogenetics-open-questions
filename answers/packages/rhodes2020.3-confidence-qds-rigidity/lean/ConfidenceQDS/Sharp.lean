module

public import ConfidenceQDS.Defs

@[expose] public section
namespace ConfidenceQDS

theorem reversed_injective (k : ℕ) : Function.Injective (reversedEnd k) := by
  intro a b h
  unfold reversedEnd at h
  split_ifs at h <;> omega

theorem ordered_pairings {k : ℕ} (p : OrderedQuad k) :
    rankQuartet Fin.val p = 0 ∧
    rankQuartet (reversedEnd k) p = if p.val.2.1.val < k then 0 else 2 := by
  obtain ⟨⟨a,b,c,d⟩, hab, hbc, hcd⟩ := p
  change a < b at hab
  change b < c at hbc
  change c < d at hcd
  have h : Together Fin.val a b c d := Or.inl ⟨by omega, by omega, by omega, by omega⟩
  simp only [rankQuartet, h, ite_true, true_and]
  have ha : a.val < k := by omega
  by_cases hb : b.val < k
  · have h1 : Together (reversedEnd k) a b c d := by
      left
      unfold reversedEnd
      simp only [ha, hb, ite_true]
      split_ifs <;> omega
    simp [h1, hb]
  have hc : ¬c.val < k := by omega
  have hd : ¬d.val < k := by omega
  simp only [Together, reversedEnd, ha, hb, hc, hd, ite_true, ite_false]
  split_ifs <;> omega

theorem reversed_difference {k : ℕ} (p : OrderedQuad k) :
    rankQuartet Fin.val p ≠ rankQuartet (reversedEnd k) p ↔
      p ∈ Finset.univ.image (endQuad (k := k)) := by
  obtain ⟨h1,h2⟩ := ordered_pairings p
  rw [h1, h2, Finset.mem_image]
  constructor
  · intro h
    obtain ⟨⟨a,b,c,d⟩, hab, hbc, hcd⟩ := p
    change a < b at hab
    change b < c at hbc
    change c < d at hcd
    change (0 : Fin 3) ≠ (if b.val < k then 0 else 2) at h
    split at h
    · exact (h rfl).elim
    refine ⟨⟨a.val, by omega⟩, Finset.mem_univ _, ?_⟩
    apply Subtype.ext
    simp only [endQuad, Prod.mk.injEq]
    refine ⟨trivial, Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩ <;> simp only <;> omega
  · rintro ⟨i, _, rfl⟩
    simp [endQuad]

theorem end_count (k : ℕ) :
    (Finset.univ.image (endQuad (k := k))).card = k := by
  have hi : Function.Injective (endQuad (k := k)) := by
    intro a b h
    have he := congrArg (fun p : OrderedQuad k => p.val.1.val) h
    exact Fin.ext he
  rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin]

theorem midpoint_table (k : ℕ) (hk : 0 < k) :
    (rankQuartet Fin.val : OrderedQuad k → Fin 3) ≠ rankQuartet (reversedEnd k) ∧
    ∃ y : OrderedQuad k → Fin 3,
      reportLoss (fun _ => 1) y (rankQuartet Fin.val) = (↑(k/2 : ℕ) : ℝ) ∧
      reportLoss (fun _ => 1) y (rankQuartet (reversedEnd k)) = (↑(k - k/2 : ℕ) : ℝ) := by
  let D := Finset.univ.image (endQuad (k := k))
  have hd : D.card = k := end_count k
  let q : OrderedQuad k → Fin 3 := rankQuartet Fin.val
  let r : OrderedQuad k → Fin 3 := rankQuartet (reversedEnd k)
  have hm (p : OrderedQuad k) : q p ≠ r p ↔ p ∈ D := reversed_difference p
  constructor
  · obtain ⟨p, hp⟩ := Finset.card_pos.mp (hd.symm ▸ hk : 0 < D.card)
    exact fun heq => (hm p).mpr hp (congrFun heq p)
  have hb : k/2 ≤ D.card := by omega
  obtain ⟨S, hS, hc⟩ := Finset.exists_subset_card_eq hb
  let y (p : OrderedQuad k) := if p ∈ S then r p else q p
  have sum (F : Finset (OrderedQuad k)) :
      (∑ p, if p ∈ F then (1 : ℝ) else 0) = F.card := by
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  refine ⟨y, ?_, ?_⟩
  · rw [← hc, ← sum S]
    apply Finset.sum_congr rfl
    intro p _
    by_cases h : p ∈ S
    · have hn := ((hm p).mpr (hS h)).symm
      change mismatch 1 (y p) (q p) = _
      simp [y, mismatch, h, hn]
    simp [y, mismatch, h, q]
  · have hcard : (D \ S).card = k-k/2 := by
      rw [Finset.card_sdiff_of_subset hS, hd, hc]
    rw [← hcard, ← sum (D \ S)]
    apply Finset.sum_congr rfl
    intro p _
    change mismatch 1 (y p) (r p) = _
    by_cases hs : p ∈ S
    · simp [y, hs, mismatch]
    by_cases hp : p ∈ D
    · simp [y, hs, hp, mismatch, (hm p).mpr hp]
    have he := not_ne_iff.mp (mt (hm p).mp hp)
    simp [y, hs, hp, mismatch, he]

end ConfidenceQDS
