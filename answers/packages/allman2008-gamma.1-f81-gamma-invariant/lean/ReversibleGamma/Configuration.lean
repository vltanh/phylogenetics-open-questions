module

public import ReversibleGamma.Defs

@[expose] public noncomputable section

namespace ReversibleGamma

/-- With two distance levels on a resolved quartet, some tied cherry has the short
distance. The longer opposite pendant then satisfies the bounds used in Fork.  Paper `lem:tied`. -/
theorem tied_cherry {a b c d e s l : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (he : 0 < e) (hl : s < l)
    (ab : a+b = s ∨ a+b = l) (cd : c+d = s ∨ c+d = l)
    (ac : a+c+e = s ∨ a+c+e = l) (ad : a+d+e = s ∨ a+d+e = l)
    (bd : b+d+e = s ∨ b+d+e = l) :
    (c = d ∧ c+d = s ∧ d ≤ b ∧ b ≤ e+d ∧ b+e+d = l) ∨
    (a = b ∧ a+b = s ∧ b ≤ d ∧ d ≤ e+b ∧ d+e+b = l) := by
  have habs : s ≤ a+b := ab.elim (fun h => h.ge) (fun h => hl.le.trans h.ge)
  have hcds : s ≤ c+d := cd.elim (fun h => h.ge) (fun h => hl.le.trans h.ge)
  have top : b+e+d = l := by
    rcases bd with h|h <;> linarith
  have tied : a=b ∨ c=d := by
    by_contra! hn
    rcases ad with h|h
    · rcases ac with h'|h' <;> linarith [lt_of_le_of_ne hcd hn.2]
    · linarith [lt_of_le_of_ne hab hn.1]
  have short : (c=d ∧ c+d=s) ∨ (a=b ∧ a+b=s) := by
    rcases tied with h|h
    · rcases ab with h₁|h₁
      · exact Or.inr ⟨h, h₁⟩
      · left
        have hx : a+c+e = l := ac.resolve_left (by intro bad; linarith)
        constructor
        · linarith
        · exact cd.resolve_right (by intro bad; linarith)
    · rcases cd with h₁|h₁
      · exact Or.inl ⟨h, h₁⟩
      · right
        have hx : a+c+e = l := ac.resolve_left (by intro bad; linarith)
        constructor
        · linarith
        · exact ab.resolve_right (by intro bad; linarith)
  rcases short with h|h
  · left
    obtain ⟨h₁,h₂⟩ := h
    refine ⟨h₁,h₂,by linarith,?_,top⟩
    rcases ac with h₃|h₃
    · rcases ab with h₄|h₄ <;> linarith
    · rcases ab with h₄|h₄ <;> linarith
  · right
    obtain ⟨h₁,h₂⟩ := h
    refine ⟨h₁,h₂,by linarith,?_,by linarith⟩
    rcases ac with h₃|h₃
    · rcases cd with h₄|h₄ <;> linarith
    · rcases cd with h₄|h₄ <;> linarith

end ReversibleGamma
