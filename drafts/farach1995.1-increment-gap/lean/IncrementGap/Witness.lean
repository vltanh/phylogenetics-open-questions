import IncrementGap.Proof

namespace IncrementGap

variable {V C : Type*} [DecidableEq V] [DecidableEq C]

theorem third_ne_left (k p : Fin 3) (h : k ≠ p) : third k p ≠ k := by
  fin_cases k <;> fin_cases p <;> simp_all [third]

theorem third_ne_right (k p : Fin 3) (h : k ≠ p) : third k p ≠ p := by
  fin_cases k <;> fin_cases p <;> simp_all [third]

theorem third_remaining (k p l : Fin 3) (hkp : k ≠ p) (hlk : l ≠ k)
    (hlt : l ≠ third k p) : l = p := by
  fin_cases k <;> fin_cases p <;> fin_cases l <;> simp_all [third]

theorem third_injective (k l p : Fin 3) (hk : k ≠ p) (hl : l ≠ p)
    (hkl : k ≠ l) : third k p ≠ third l p := by
  fin_cases k <;> fin_cases l <;> fin_cases p <;> simp_all [third]

theorem depth_nonneg (f : V → Bool) (p : C → Fin 3) (x : Label V C) :
    0 ≤ depth f p x := by
  cases x <;> simp [depth] <;> split_ifs <;> norm_num

noncomputable def witness (cl : C → Fin 3 → V × Bool) (f : V → Bool)
    (p : C → Fin 3) : Geometry (Label V C) :=
  star (depth f p) (branch cl f p) (depth_nonneg f p)

theorem witness_same (cl : C → Fin 3 → V × Bool) (f : V → Bool)
    (p : C → Fin 3) (x y : Label V C)
    (h : branch cl f p x = branch cl f p y) :
    (witness cl f p).d x y = |depth f p x - depth f p y| :=
  star_same _ _ _ _ _ h

theorem witness_diff (cl : C → Fin 3 → V × Bool) (f : V → Bool)
    (p : C → Fin 3) (x y : Label V C)
    (h : branch cl f p x ≠ branch cl f p y) :
    (witness cl f p).d x y = depth f p x + depth f p y :=
  star_diff _ _ _ _ _ h

-- The table lemma covers the two possible ray relationships for every pair.
-- The explicit embedding and table entries are checked separately in the paper
-- and by checks/check_witness.py.
theorem witness_table (cl : C → Fin 3 → V × Bool) (f : V → Bool)
    (p : C → Fin 3)
    (same : ∀ x y, branch cl f p x = branch cl f p y →
      lower cl x y ≤ |depth f p x - depth f p y| ∧
      |depth f p x - depth f p y| ≤ lower cl x y + 4)
    (diff : ∀ x y, branch cl f p x ≠ branch cl f p y →
      lower cl x y ≤ depth f p x + depth f p y ∧
      depth f p x + depth f p y ≤ lower cl x y + 4) :
    Fits (lower cl) (witness cl f p) 4 := by
  intro x y
  by_cases h : branch cl f p x = branch cl f p y
  · rw [witness_same cl f p x y h]
    exact same x y h
  · rw [witness_diff cl f p x y h]
    exact diff x y h

end IncrementGap
