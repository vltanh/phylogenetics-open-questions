import DrMLFlow.Defs

set_option autoImplicit false

namespace DrMLFlow

theorem prefix_refl (a : Path) : Prefix a a := ⟨[], by simp⟩

theorem prefix_trans {a b c : Path} (hab : Prefix a b) (hbc : Prefix b c) :
    Prefix a c := by
  obtain ⟨x, rfl⟩ := hab
  obtain ⟨y, rfl⟩ := hbc
  exact ⟨x ++ y, by simp [List.append_assoc]⟩

theorem prefix_length {a b : Path} (h : Prefix a b) : a.length ≤ b.length := by
  obtain ⟨t, rfl⟩ := h
  simp

theorem prefix_eq_of_length {a b : Path} (h : Prefix a b) (hlen : a.length = b.length) :
    a = b := by
  obtain ⟨t, rfl⟩ := h
  have ht : t.length = 0 := by simpa using hlen.symm
  have : t = [] := List.length_eq_zero_iff.mp ht
  simp [this]

theorem prefix_antisymm {a b : Path} (hab : Prefix a b) (hba : Prefix b a) : a = b :=
  prefix_eq_of_length hab (Nat.le_antisymm (prefix_length hab) (prefix_length hba))

theorem prefix_strict_length {a b : Path} (h : Prefix a b) (hne : a ≠ b) :
    a.length < b.length := by
  have hle := prefix_length h
  have hnot : a.length ≠ b.length := fun heq => hne (prefix_eq_of_length h heq)
  omega

theorem prefixes_comparable {a b c : Path} (ha : Prefix a c) (hb : Prefix b c) :
    Prefix a b ∨ Prefix b a := by
  induction a generalizing b c with
  | nil => exact Or.inl ⟨b, by simp⟩
  | cons x xs ih =>
    cases b with
    | nil => exact Or.inr ⟨x :: xs, by simp⟩
    | cons y ys =>
      obtain ⟨r, hr⟩ := ha
      obtain ⟨s, hs⟩ := hb
      have heq : x :: (xs ++ r) = y :: (ys ++ s) := by
        simpa using hr.symm.trans hs
      have hhead : x = y := (List.cons.inj heq).1
      have htail : xs ++ r = ys ++ s := (List.cons.inj heq).2
      subst y
      rcases ih (b := ys) (c := xs ++ r) ⟨r, rfl⟩ ⟨s, htail⟩ with h | h
      · obtain ⟨t, rfl⟩ := h
        exact Or.inl ⟨t, by simp⟩
      · obtain ⟨t, rfl⟩ := h
        exact Or.inr ⟨t, by simp⟩

end DrMLFlow
