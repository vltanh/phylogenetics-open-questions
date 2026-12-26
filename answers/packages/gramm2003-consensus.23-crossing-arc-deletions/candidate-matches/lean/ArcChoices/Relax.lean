module
public import ArcChoices.Charge
@[expose] public noncomputable section
namespace ArcChoices
open scoped Classical
open Finset
variable {n m : ℕ} {A : Word n} {B : Word m} {p q : Cell n m}

theorem cover_decision (A : Word n) (B : Word m) (L : ℕ) :
    (∃ l, ArcAligned A B l ∧ L ≤ l.length) ↔
      ∃ R, Covers A B (viable A B L) R ∧ R.card + L ≤ (viable A B L).card := by
  rw [viable_independent]
  let V := viable A B L
  constructor
  · rintro ⟨I,h,hI,len⟩
    refine ⟨V \ I,⟨sdiff_subset,?_⟩,?_⟩
    · intro p hp q hq ne bad
      by_cases e : p ∈ I
      · exact .inr (mem_sdiff.mpr ⟨hq,fun t => bad (hI p e q t ne)⟩)
      exact .inl (mem_sdiff.mpr ⟨hp,e⟩)
    exact (Nat.add_le_add_left len _).trans (card_sdiff_add_card_eq_card h).le
  rintro ⟨R,⟨hr,h⟩,len⟩
  refine ⟨V \ R,sdiff_subset,?_,?_⟩
  · intro p hp q hq ne
    obtain ⟨pV,pu⟩ := mem_sdiff.mp hp
    obtain ⟨qV,qu⟩ := mem_sdiff.mp hq
    exact by_contra fun bad => (h p pV q qV ne bad).elim pu qu
  have eq := card_sdiff_add_card_eq_card hr
  dsimp [V]
  omega

theorem relaxation (A : Word n) (B : Word m) (L : ℕ)
    (S T : Finset (Cell n m))
    (best : ∀ I J, Half A B (viable A B L) I J →
      2 * I.card + J.card ≤ 2 * S.card + T.card)
    (sol : ∃ l, ArcAligned A B l ∧ L ≤ l.length) :
    2 * L ≤ 2 * S.card + T.card := by
  obtain ⟨I,hi,h,len⟩ := (viable_independent A B L).mp sol
  have le := best I ∅ ⟨hi,empty_subset _,h,by simp⟩
  omega

theorem charge_exponent (A : Word n) (B : Word m) (L : ℕ)
    (S T D : Finset (Cell n m)) (f : Cell n m → Fin n ⊕ Fin m)
    (h : Half A B (viable A B L) S T) (c : Charge (viable A B L) D f) :
    2 * S.card + T.card - 2 * L ≤ n + m - 2 * L + D.card := by
  have le := charge_bound A B _ S T D f h c
  omega

end ArcChoices
