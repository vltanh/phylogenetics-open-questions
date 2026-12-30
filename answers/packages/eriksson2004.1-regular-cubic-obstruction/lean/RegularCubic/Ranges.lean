module

public import RegularCubic.Model

@[expose] public section

namespace RegularCubic

private theorem binary_pattern {a b c i j k : ℕ}
    (ha : inColumnRange 9 binaryUpper (a, i)) (hb : inColumnRange 9 binaryUpper (b, j))
    (hc : inColumnRange 9 binaryUpper (c, k)) (hab : a ≤ b) (hbc : b ≤ c)
    (hcount : a + b + c = 6) (hrank : i + j + k = 9) :
    ((a, i), (b, j), (c, k)) = ((0, 0), (0, 0), (6, 9)) ∨
    ((a, i), (b, j), (c, k)) = ((2, 3), (2, 3), (2, 3)) := by
  have hA : a ≤ 2 := by omega
  have hB : b ≤ 3 := by omega
  have hC : c ≤ 6 := by omega
  interval_cases a <;> interval_cases b <;> interval_cases c <;>
    norm_num [inColumnRange, binaryUpper, Prod.mk.injEq] at * <;> omega

private theorem regular_pattern {d a b c i j k : ℕ} (hd : 3 ≤ d)
    (ha : inColumnRange 5 (regularUpper d) (a, i))
    (hb : inColumnRange 5 (regularUpper d) (b, j))
    (hc : inColumnRange 5 (regularUpper d) (c, k))
    (hab : a ≤ b) (hbc : b ≤ c) (hcount : a + b + c = 9)
    (hrank : i + j + k = 9 * d - 3) :
    ((a, i), (b, j), (c, k)) = ((3, 3*d-1), (3, 3*d-1), (3, 3*d-1)) ∨
      ∃ r : ℕ, r ≤ 2 ∧ ((a, i), (b, j), (c, k)) = ((0, 0), (4, 4*d-3+r), (5, 5*d-r)) := by
  have hA : a ≤ 3 := by omega
  have hB : b ≤ 4 := by omega
  have hC : c ≤ 5 := hc.1
  interval_cases a <;> interval_cases b <;> interval_cases c <;>
    norm_num [inColumnRange, regularUpper, Prod.mk.injEq] at * <;> try omega
  exact ⟨j - (4*d-3), by omega, by omega, by omega⟩

theorem binary_fiber_from_ranges
    (hColumns : ∀ u, faceColumn binaryParents 2 u ↔ inColumnRange 9 binaryUpper u) :
    cubicFiber binaryParents 2 6 9 =
      {((0, 0), (0, 0), (6, 9)), ((2, 3), (2, 3), (2, 3))} := by
  ext ⟨⟨a, i⟩, ⟨b, j⟩, ⟨c, k⟩⟩
  simp only [cubicFiber, Set.mem_ofPred_eq, hColumns, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨ha, hb, hc, hab, hbc, hcount, hrank⟩
    exact binary_pattern ha hb hc
      (by rcases hab with h | h <;> omega)
      (by rcases hbc with h | h <;> omega) hcount hrank
  · rintro (h | h)
    · rcases h with ⟨⟩
      unfold inColumnRange binaryUpper lexLE
      decide
    · rcases h with ⟨⟩
      unfold inColumnRange binaryUpper lexLE
      decide

theorem regular_fiber_from_ranges (d : ℕ) (hd : 3 ≤ d)
    (hColumns : ∀ u, faceColumn (regularParents d) d u ↔ inColumnRange 5 (regularUpper d) u) :
    cubicFiber (regularParents d) d 9 (9 * d - 3) =
      {t | t = ((3, 3*d-1), (3, 3*d-1), (3, 3*d-1)) ∨
        ∃ r : ℕ, r ≤ 2 ∧ t = ((0, 0), (4, 4*d-3+r), (5, 5*d-r))} := by
  ext ⟨⟨a, i⟩, ⟨b, j⟩, ⟨c, k⟩⟩
  simp only [cubicFiber, Set.mem_ofPred_eq, hColumns]
  constructor
  · rintro ⟨ha, hb, hc, hab, hbc, hcount, hrank⟩
    exact regular_pattern hd ha hb hc
      (by rcases hab with h | h <;> omega)
      (by rcases hbc with h | h <;> omega) hcount hrank
  · rintro (h | ⟨r, hr, h⟩)
    · rcases h with ⟨⟩
      norm_num [inColumnRange, regularUpper, lexLE]
      omega
    · rcases h with ⟨⟩
      norm_num [inColumnRange, regularUpper, lexLE]
      omega

end RegularCubic
