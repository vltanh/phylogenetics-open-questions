module

public import PLRDiameter.Concentration
public import PLRDiameter.HeightBounds
public import PLRDiameter.OneSpecies

@[expose] public section

namespace PLRDiameter

open SpeciesShape

theorem diameterValue_le_height (S : SpeciesShape) (c : Path → Nat)
    (a b : ℝ) (hb : 0 ≤ b) (hab : b ≤ a) :
    diameterValue S c a b ≤ 2 * a * ((S.total [] c - 1 : Nat) : ℝ) * (S.height : ℝ) := by
  have ha : 0 ≤ a := hb.trans hab
  have hk : 0 ≤ ((S.occupied [] c - 1 : Nat) : ℝ) := Nat.cast_nonneg _
  have hcap : (S.belowCapacity [] c : ℝ) + ((S.occupied [] c - 1 : Nat) : ℝ) ≤
      (S.height : ℝ) * ((S.total [] c - 1 : Nat) : ℝ) := by
    exact_mod_cast belowCapacity_add_occupied_le_height S [] c
  unfold diameterValue
  rw [J_genes_eq_belowCapacity]
  calc
    _ ≤ 2 * a * ((S.belowCapacity [] c : ℝ) + ((S.occupied [] c - 1 : Nat) : ℝ)) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hab) hk]
    _ ≤ 2 * a * ((S.height : ℝ) * ((S.total [] c - 1 : Nat) : ℝ)) :=
      mul_le_mul_of_nonneg_left hcap (mul_nonneg (by norm_num) ha)
    _ = _ := by ring1

theorem diameterValue_concentrated (S : SpeciesShape) (m : Nat) (hm : 0 < m)
    (a b : ℝ) :
    diameterValue S (concentrated S.deepest m) a b =
      2 * a * ((m - 1 : Nat) : ℝ) * (S.height : ℝ) := by
  have ho : S.occupied [] (concentrated S.deepest m) = 1 := by
    simpa using (concentrated_deepest S [] m hm).2.1
  simp only [diameterValue, J_concentrated_deepest S m hm, ho, Nat.sub_self,
    Nat.cast_zero, mul_zero, add_zero, Nat.cast_mul]
  ring1

/-- Maximum diameter over all multiplicities of a fixed nonempty population
on a fixed species tree, with an actual diameter-attaining population. -/
theorem fixed_total_diameter_max (S : SpeciesShape) (m : Nat) (hm : 0 < m)
    (a b : ℝ) (hb : 0 ≤ b) (hab : b ≤ a) :
    (∀ c : Path → Nat, S.total [] c = m →
      diameterValue S c a b ≤ 2 * a * ((m - 1 : Nat) : ℝ) * (S.height : ℝ)) ∧
    ∃ c : Path → Nat, S.total [] c = m ∧
      diameterValue S c a b = 2 * a * ((m - 1 : Nat) : ℝ) * (S.height : ℝ) ∧
      IsDiameter S c a b (2 * a * ((m - 1 : Nat) : ℝ) * (S.height : ℝ)) := by
  constructor
  · intro c hc
    simpa [hc] using diameterValue_le_height S c a b hb hab
  · let c := concentrated S.deepest m
    have ht : S.total [] c = m := by
      simpa [c] using (concentrated_deepest S [] m hm).1
    have hg : S.genes [] c ≠ [] := by
      intro h
      simp [total, h] at ht
      omega
    have hd := diameterValue_concentrated S m hm a b
    have hi := weighted_diameter_all_species S c hg a b hb hab
    change diameterValue S c a b = _ at hd
    rw [hd] at hi
    exact ⟨c, ht, hd, hi⟩

theorem diameterValue_le_sizes (S : SpeciesShape) (c : Path → Nat)
    (n m : Nat) (hn : S.leafSet.card = n) (hm : S.total [] c = m)
    (a b : ℝ) (hb : 0 ≤ b) (hab : b ≤ a) :
    diameterValue S c a b ≤ 2 * a * ((m - 1 : Nat) : ℝ) * ((n - 1 : Nat) : ℝ) := by
  have ha : 0 ≤ a := hb.trans hab
  have hh : (S.height : ℝ) ≤ ((n - 1 : Nat) : ℝ) := by
    exact_mod_cast (show S.height ≤ n - 1 by simpa [hn] using height_le_card_sub_one S)
  calc
    _ ≤ 2 * a * ((m - 1 : Nat) : ℝ) * (S.height : ℝ) := by
      simpa [hm] using diameterValue_le_height S c a b hb hab
    _ ≤ _ := mul_le_mul_of_nonneg_left hh
      (mul_nonneg (mul_nonneg (by norm_num) ha) (Nat.cast_nonneg _))

/-- The sharp maximum over all binary species shapes with n leaves and all
gene multiplicities totaling m; a caterpillar and deepest-leaf concentration attain it. -/
theorem fixed_sizes_diameter_max (n m : Nat) (hn : 0 < n) (hm : 0 < m)
    (a b : ℝ) (hb : 0 ≤ b) (hab : b ≤ a) :
    (∀ (S : SpeciesShape) (c : Path → Nat), S.leafSet.card = n → S.total [] c = m →
      diameterValue S c a b ≤ 2 * a * ((m - 1 : Nat) : ℝ) * ((n - 1 : Nat) : ℝ)) ∧
    ∃ (S : SpeciesShape) (c : Path → Nat), S.leafSet.card = n ∧ S.total [] c = m ∧
      diameterValue S c a b = 2 * a * ((m - 1 : Nat) : ℝ) * ((n - 1 : Nat) : ℝ) ∧
      IsDiameter S c a b (2 * a * ((m - 1 : Nat) : ℝ) * ((n - 1 : Nat) : ℝ)) := by
  constructor
  · intro S c hc ht
    exact diameterValue_le_sizes S c n m hc ht a b hb hab
  · obtain ⟨_, c, ht, hd, hi⟩ := fixed_total_diameter_max (caterpillar (n - 1)) m hm a b hb hab
    refine ⟨caterpillar (n - 1), c, ?_, ht, ?_, ?_⟩
    · rw [caterpillar_card]
      omega
    · simpa only [caterpillar_height] using hd
    · simpa only [caterpillar_height] using hi

end PLRDiameter
