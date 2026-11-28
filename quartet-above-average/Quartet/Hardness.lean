import Mathlib.Tactic

namespace Quartet.Hardness
def nae (a b c : Bool) : Prop := ¬ (a=b ∧ b=c)
instance (a b c : Bool) : Decidable (nae a b c) := by unfold nae; infer_instance

theorem clause : ∀ a b c : Bool, (a || b || c) = true ↔
    ∃ z : Bool, nae a b z ∧ nae (!z) c false := by decide +kernel

def between (a s b : ℚ) : Prop := a < s ∧ s < b ∨ b < s ∧ s < a

/-- An open interval of choices allows every clause to use a fresh witness. -/
theorem nae_interval {p q r : ℚ} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) (hpq : p ≠ q) :
    (¬ ((0<p ∧ 0<q ∧ 0<r) ∨ (p<0 ∧ q<0 ∧ r<0))) ↔
    ∃ lo hi : ℚ, lo<hi ∧ ∀ s, lo<s → s<hi → between p s q ∧ between s 0 r := by
  constructor
  · intro h
    rcases lt_or_gt_of_ne hpq with hlt|hlt <;> rcases lt_or_gt_of_ne hr with hneg|hpos
    · refine ⟨max p 0, q, ?_, ?_⟩
      · apply max_lt hlt; by_contra! hh; exact h (Or.inr ⟨by linarith, lt_of_le_of_ne hh hq, hneg⟩)
      · intro s hs hq'; simp only [max_lt_iff] at hs; exact ⟨Or.inl ⟨hs.1,hq'⟩, Or.inr ⟨hneg,hs.2⟩⟩
    · refine ⟨p, min q 0, ?_, ?_⟩
      · apply lt_min hlt; by_contra! hh; exact h (Or.inl ⟨lt_of_le_of_ne hh (Ne.symm hp), by linarith, hpos⟩)
      · intro s hs hq'; simp only [lt_min_iff] at hq'; exact ⟨Or.inl ⟨hs,hq'.1⟩, Or.inl ⟨hq'.2,hpos⟩⟩
    · refine ⟨max q 0, p, ?_, ?_⟩
      · apply max_lt hlt; by_contra! hh; exact h (Or.inr ⟨lt_of_le_of_ne hh hp, by linarith, hneg⟩)
      · intro s hs hp'; simp only [max_lt_iff] at hs; exact ⟨Or.inr ⟨hs.1,hp'⟩, Or.inr ⟨hneg,hs.2⟩⟩
    · refine ⟨q, min p 0, ?_, ?_⟩
      · apply lt_min hlt; by_contra! hh; exact h (Or.inl ⟨by linarith, lt_of_le_of_ne hh (Ne.symm hq), hpos⟩)
      · intro s hs hp'; simp only [lt_min_iff] at hp'; exact ⟨Or.inr ⟨hs,hp'.1⟩, Or.inl ⟨hp'.2,hpos⟩⟩
  · rintro ⟨lo,hi,hl,h⟩ hs
    obtain ⟨v,hv,hv'⟩ := exists_between hl
    obtain ⟨h1,h2⟩ := h v hv hv'
    rcases h1 with ⟨h1,h2a⟩|⟨h1,h2a⟩ <;> rcases h2 with ⟨h3,h4⟩|⟨h3,h4⟩ <;> rcases hs with ⟨h5,h6,h7⟩|⟨h5,h6,h7⟩ <;> linarith

end Quartet.Hardness
