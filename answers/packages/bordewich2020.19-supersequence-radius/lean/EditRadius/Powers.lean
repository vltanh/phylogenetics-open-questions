module

public import EditRadius.Floor
public import EditRadius.Extreme
public import EditRadius.Slide

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem combine_weights (E p l : ℕ) (hp : 0 < p) (hl : l ≤ p*E)
    (g : Count E → ℕ) (hg : g 0 = l)
    (len : ∀ c, Nat.dist (p*c.val) l ≤ g c) :
    ∃ w, rounds (sep p) g w ∧ mass w ≤ 2*p^2*(E+1)^2 := by
  sorry

theorem power_weights (A U : Word) (E : ℕ) (hu : 0 < U.length)
    (len : A.length ≤ U.length*E) :
    ∃ w : Count E → ℕ,
      rounds (sep U.length) (fun c => lev A (copies U c.val)) w ∧
      mass w ≤ 2*U.length^2*(E+1)^2 := by
  sorry

end EditRadius
