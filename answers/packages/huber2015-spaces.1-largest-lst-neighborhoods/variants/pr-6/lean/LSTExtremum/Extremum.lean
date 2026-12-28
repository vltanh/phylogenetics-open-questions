module

public import LSTExtremum.Counts

@[expose] public section

namespace LSTExtremum

theorem residue_le_six (n : ℕ) : residue n ≤ 6 := by
  simp only [residue, target]
  omega

theorem target_le_deficit (C : Cactus) : target (taxa C) ≤ deficit C := by
  have h := deficit_bound C
  simp only [target]
  omega

theorem score_le_maximum (C : Cactus) : lstScore C ≤ maximum (taxa C) := by
  have h := target_le_deficit C
  have hs := score_deficit C
  simp only [maximum]
  omega

/-- Equality completely characterizes the maximizing topology. -/
theorem score_eq_maximum_iff (C : Cactus) :
    lstScore C = maximum (taxa C) ↔ ExtremalStructure C := by
  have hs := score_deficit C
  have hb := deficit_bound C
  constructor
  · intro h
    have hd : deficit C = target (taxa C) := by
      simp only [maximum] at h
      omega
    have ht : triangles C = 0 := by simp only [target] at hd; omega
    have he : excess C = 0 := by simp only [target] at hd; omega
    have hl : links C = 0 := by simp only [target] at hd; omega
    refine ⟨ht, he, hl, ?_⟩
    simp only [deficit, ht, he, hl] at hd
    omega
  · rintro ⟨ht, he, hl, htree⟩
    simp only [deficit, ht, he, hl, htree] at hs
    simp only [maximum]
    omega

/-- A maximum can contain at most six squares; all other cycles are pentagons. -/
theorem extremal_square_bound (C : Cactus) (h : ExtremalStructure C) :
    squares C ≤ 6 := by
  obtain ⟨ht, he, hl, htree⟩ := h
  have hb := deficit_bound C
  simp only [deficit, ht, he, hl, htree, target] at hb
  omega

/-- The residue-dependent stability estimate. -/
theorem near_maximum_obstructions_sharp (C : Cactus) (q : ℕ)
    (h : maximum (taxa C) - q ≤ lstScore C) :
    9 * triangles C + squares C + 13 * excess C + 11 * links C ≤
      7 * q + residue (taxa C) := by
  have hs := score_deficit C
  have hb := deficit_bound C
  have hd : deficit C ≤ target (taxa C) + q := by
    simp only [maximum] at h
    omega
  simp only [target] at hd
  simp only [residue, target]
  omega

/-- A uniform stability estimate independent of the number of taxa modulo seven. -/
theorem near_maximum_obstructions (C : Cactus) (q : ℕ)
    (h : maximum (taxa C) - q ≤ lstScore C) :
    9 * triangles C + squares C + 13 * excess C + 11 * links C ≤ 7 * q + 6 := by
  have hs := near_maximum_obstructions_sharp C q h
  have hr := residue_le_six (taxa C)
  omega

/-- The seven residue classes leave at most three possible square counts. -/
theorem extremal_residue (C : Cactus) (h : ExtremalStructure C) :
    squares C + 3 * (2 * trees C + 1 - cycles C) =
      7 * target (taxa C) + 5 - taxa C := by
  obtain ⟨ht, he, hl, htree⟩ := h
  have hb := cycle_bound C
  have hd := deficit_bound C
  have hbal := leaf_balance C
  simp only [hl] at hb
  simp only [taxa, deficit, ht, he, hl] at hd
  simp only [ht, he, taxa] at hbal ⊢
  simp only [taxa] at htree
  omega

/-- At most three numerical cycle-count profiles remain: the unused cycle
capacity is 0, 1, or 2 and determines the square count uniquely. -/
theorem extremal_cycle_profiles (C : Cactus) (h : ExtremalStructure C) :
    ∃ d : Fin 3,
      2 * trees C + 1 - cycles C = d.val ∧
      squares C + 3 * d.val = residue (taxa C) := by
  have he := extremal_residue C h
  have hr := residue_le_six (taxa C)
  have hd : 2 * trees C + 1 - cycles C < 3 := by
    simp only [residue] at hr
    omega
  refine ⟨⟨2 * trees C + 1 - cycles C, hd⟩, rfl, ?_⟩
  simpa only [residue] using he

end LSTExtremum
