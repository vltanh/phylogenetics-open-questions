import RobustOrientations.Defs
import Mathlib.Algebra.Order.Ring.Unbundled.Rat

namespace RobustOrientations

def Step (b : Bool) (x y : ℚ) : Prop := if b then y < x else x < y

private theorem lt_midpoint {a z : ℚ} (h : a < z) : a < (a + z) / 2 := by
  apply (Rat.lt_div_iff (by decide : (0 : ℚ) < 2)).mpr
  simpa only [mul_two] using (Rat.add_lt_add_left (c := a)).mpr h

private theorem midpoint_lt {a z : ℚ} (h : a < z) : (a + z) / 2 < z := by
  apply (Rat.div_lt_iff (by decide : (0 : ℚ) < 2)).mpr
  simpa only [mul_two] using (Rat.add_lt_add_right (c := z)).mpr h

private theorem lt_add_one (a : ℚ) : a < a + 1 := by
  simpa only [add_zero] using
    (Rat.add_lt_add_left (c := a)).mpr (show (0 : ℚ) < 1 by decide)

private theorem sub_one_lt (a : ℚ) : a - 1 < a :=
  Rat.sub_lt_iff.mpr (lt_add_one a)

/-- A signed path can join any two prescribed heights unless all its signs agree. -/
theorem interpolate (k : ℕ) (hk : 0 < k) (b : ℕ → Bool) (a z : ℚ)
    (hf : (∀ i, i < k → b i = false) → a < z)
    (hb : (∀ i, i < k → b i = true) → z < a) :
    ∃ p : ℕ → ℚ, p 0 = a ∧ p k = z ∧ ∀ i, i < k → Step (b i) (p i) (p (i + 1)) := by
  induction k generalizing a z b with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst k
      refine ⟨fun i => if i = 0 then a else z, by simp, by simp, ?_⟩
      intro i hi
      have hi0 : i = 0 := by omega
      subst i
      cases h : b 0
      · simpa [Step, h] using hf (by
          intro i hi
          have hi0 : i = 0 := by omega
          simpa [hi0] using h)
      · simpa [Step, h] using hb (by
          intro i hi
          have hi0 : i = 0 := by omega
          simpa [hi0] using h)
    · have hkpos : 0 < k := by omega
      have chooseHeight : ∃ c : ℚ, Step (b 0) a c ∧
          ((∀ i, i < k → b (i + 1) = false) → c < z) ∧
          ((∀ i, i < k → b (i + 1) = true) → z < c) := by
        by_cases hF : ∀ i, i < k → b (i + 1) = false
        · have hnB : ¬ (∀ i, i < k → b (i + 1) = true) := by
            intro hB
            have := hF 0 hkpos
            have := hB 0 hkpos
            simp_all
          cases h : b 0
          · have haz : a < z := hf (by
              intro i hi
              cases i with
              | zero => exact h
              | succ i => exact hF i (by omega))
            refine ⟨(a + z) / 2, ?_, ?_, fun hB => False.elim (hnB hB)⟩
            · simpa only [Step, h, Bool.false_eq_true, ↓reduceIte] using lt_midpoint haz
            · intro _; exact midpoint_lt haz
          · refine ⟨min a z - 1, ?_, ?_, fun hB => False.elim (hnB hB)⟩
            · simpa only [Step, h, ↓reduceIte] using
                lt_of_lt_of_le (sub_one_lt (min a z)) (min_le_left a z)
            · intro _; exact lt_of_lt_of_le (sub_one_lt (min a z)) (min_le_right a z)
        · by_cases hB : ∀ i, i < k → b (i + 1) = true
          · cases h : b 0
            · refine ⟨max a z + 1, ?_, fun hh => False.elim (hF hh), ?_⟩
              · simpa only [Step, h, Bool.false_eq_true, ↓reduceIte] using
                  lt_of_le_of_lt (le_max_left a z) (lt_add_one (max a z))
              · intro _; exact lt_of_le_of_lt (le_max_right a z) (lt_add_one (max a z))
            · have hza : z < a := hb (by
                intro i hi
                cases i with
                | zero => exact h
                | succ i => exact hB i (by omega))
              refine ⟨(a + z) / 2, ?_, fun hh => False.elim (hF hh), ?_⟩
              · simpa only [Step, h, ↓reduceIte, add_comm] using midpoint_lt hza
              · intro _; simpa only [add_comm] using lt_midpoint hza
          · cases h : b 0
            · refine ⟨a + 1, ?_, fun h => False.elim (hF h), fun h => False.elim (hB h)⟩
              simpa only [Step, h, Bool.false_eq_true, ↓reduceIte] using lt_add_one a
            · refine ⟨a - 1, ?_, fun h => False.elim (hF h), fun h => False.elim (hB h)⟩
              simpa only [Step, h, ↓reduceIte] using sub_one_lt a
      obtain ⟨c, hac, hcf, hcb⟩ := chooseHeight
      obtain ⟨p, hp0, hpk, hp⟩ := ih hkpos (fun i => b (i + 1)) c z hcf hcb
      refine ⟨fun i => if i = 0 then a else p (i - 1), by simp, ?_, ?_⟩
      · simpa using hpk
      · intro i hi
        cases i with
        | zero => simpa [hp0] using hac
        | succ i => simpa using hp i (by omega)

theorem endpoint_lt (k : ℕ) (hk : 0 < k) (p : ℕ → ℚ)
    (h : ∀ i, i < k → p i < p (i + 1)) : p 0 < p k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · simpa [hk0] using h 0 (by omega)
    · exact lt_trans (ih (by omega) (by intro i hi; exact h i (by omega))) (h k (by omega))

end RobustOrientations
