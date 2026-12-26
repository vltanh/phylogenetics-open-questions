import SuccinctGDL.Defs

set_option autoImplicit false

namespace SuccinctGDL

theorem below_refl (a : Path) : Below a a := ⟨[], by simp⟩

theorem below_trans {a b c : Path} (hab : Below a b) (hbc : Below b c) :
    Below a c := by
  obtain ⟨t, rfl⟩ := hab
  obtain ⟨s, rfl⟩ := hbc
  exact ⟨s ++ t, by simp [List.append_assoc]⟩

theorem path_cases (a : Path) : a = [] ∨ ∃ p b, a = p ++ [b] := by
  induction a with
  | nil => exact Or.inl rfl
  | cons b t ih =>
    rcases ih with rfl | ⟨p, c, rfl⟩
    · exact Or.inr ⟨[], b, rfl⟩
    · exact Or.inr ⟨b :: p, c, by simp⟩

@[simp] theorem up_append (p : Path) (b : Bool) : up (p ++ [b]) = p := by
  simp [up, List.reverse_append]

theorem below_up (a : Path) : Below a (up a) := by
  rcases path_cases a with rfl | ⟨p, b, rfl⟩
  · exact below_refl []
  · exact ⟨[b], by simp⟩

theorem below_length {a b : Path} (h : Below a b) : b.length ≤ a.length := by
  obtain ⟨t, rfl⟩ := h
  simp

/-- On an ancestor chain, the parent step is permitted exactly when the two
current images are distinct. This is the constant-time guard used by the code. -/
theorem below_up_iff_ne {a b : Path} (hab : Below a b) (ha : a ≠ []) :
    Below (up a) b ↔ a ≠ b := by
  constructor
  · intro hup heq
    have hlen := below_length hup
    rcases path_cases a with h | ⟨p, bit, h⟩
    · exact ha h
    · rw [← heq, h] at hlen
      simp at hlen
  · intro hne
    obtain ⟨t, ht⟩ := hab
    rcases path_cases t with h | ⟨p, bit, h⟩
    · apply (hne ?_).elim
      simpa [h] using ht
    · rw [h, ← List.append_assoc] at ht
      rw [ht, up_append]
      exact ⟨p, rfl⟩

theorem not_below_both (s a : Path) :
    ¬(Below a (s ++ [false]) ∧ Below a (s ++ [true])) := by
  rintro ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
  have heq : s ++ false :: p = s ++ true :: q := by
    simpa [List.append_assoc] using hp.symm.trans hq
  have hcons : false :: p = true :: q := (List.append_right_inj s).mp heq
  cases hcons

theorem separated_of_below {s a b a' b' : Path}
    (hs : Separated s a' b') (ha : Below a a') (hb : Below b b') :
    Separated s a b := by
  rcases hs with ⟨hl, hr⟩ | ⟨hr, hl⟩
  · exact Or.inl ⟨below_trans ha hl, below_trans hb hr⟩
  · exact Or.inr ⟨below_trans ha hr, below_trans hb hl⟩

theorem not_separated_same_branch {s a b : Path} (bit : Bool)
    (ha : Below a (s ++ [bit])) (hb : Below b (s ++ [bit])) :
    ¬Separated s a b := by
  cases bit with
  | false =>
    rintro (⟨_, hbr⟩ | ⟨har, _⟩)
    · exact not_below_both s b ⟨hb, hbr⟩
    · exact not_below_both s a ⟨ha, har⟩
  | true =>
    rintro (⟨hal, _⟩ | ⟨_, hbl⟩)
    · exact not_below_both s a ⟨hal, ha⟩
    · exact not_below_both s b ⟨hbl, hb⟩

end SuccinctGDL
