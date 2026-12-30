import FitchSupport.Character
import FitchSupport.Transient

/-! Height thresholds for every support budget, starting at a budget of one. -/
namespace SupportBudgets
open FitchSupport

/-- The largest simultaneous height allowed by two child cutoffs. -/
def join (r a b : ℕ) := min (min (a+r) (b+r)) ((a+b+r+1)/2)

theorem join_iff {r a b h : ℕ} (hr : 0 < r) :
    h ≤ join r a b ↔ ∃ d : Split r, h-d.left ≤ a ∧ h-d.right ≤ b := by
  unfold join
  constructor
  · intro H
    refine ⟨⟨max 1 (h-a), max 1 (h-b), by omega, by omega, by omega⟩, ?_, ?_⟩ <;>
      simp only <;> omega
  · rintro ⟨d,L,R⟩
    have := d.left_pos
    have := d.right_pos
    have := d.budget
    omega

/-- Index k represents a budget of k+1 leaves carrying the root state. -/
def height (r : ℕ) (k : ℕ) : ℕ :=
  match k with
  | 0 => 0
  | n+1 => Finset.univ.sup (fun i : Fin (n+1) =>
      join r (height r i.val) (height r (n-i.val)))
termination_by k
decreasing_by all_goals omega

private theorem positive {r f} (L : Law r f) (h : ℕ) : 1 ≤ f h := by
  simpa only [L.initial] using L.mono (Nat.zero_le h)

/-- The dual recurrence is exact for any Fitch support law, with no dependence
on the height in the number of recurrence entries needed for a given budget. -/
theorem cutoff {r f} (hr : 0 < r) (L : Law r f) (k h : ℕ) :
    f h ≤ k+1 ↔ h ≤ height r k := by
  induction k using Nat.strong_induction_on generalizing h with
  | h k ih =>
    cases k with
    | zero =>
      rw [height]
      constructor
      · intro H
        by_contra nh
        obtain ⟨d, eq⟩ := L.attain h (by omega)
        have := positive L (h-d.left)
        have := positive L (h-d.right)
        omega
      · intro H
        have : h=0 := by omega
        simp [this, L.initial]
    | succ n =>
      rw [height]
      by_cases hz : h=0
      · subst h
        simp [L.initial]
      rw [Finset.le_sup_iff (show 0 < h by omega)]
      constructor
      · intro H
        obtain ⟨d, eq⟩ := L.attain h (by omega)
        have posL := positive L (h-d.left)
        have posR := positive L (h-d.right)
        let i : Fin (n+1) := ⟨f (h-d.left)-1, by omega⟩
        refine ⟨i, Finset.mem_univ _, (join_iff hr).2 ⟨d, ?_, ?_⟩⟩
        · apply (ih i.val i.isLt _).mp
          dsimp [i]
          omega
        · apply (ih (n-i.val) (by omega) _).mp
          dsimp [i]
          omega
      · rintro ⟨i, _, H⟩
        obtain ⟨d, hl, hr'⟩ := (join_iff hr).1 H
        have hl' := (ih i.val i.isLt _).mpr hl
        have hr'' := (ih (n-i.val) (by omega) _).mpr hr'
        have := L.upper h (by omega) d
        have := i.isLt
        omega

/-- Literal Fitch root calls and leaf colorings, for all alphabets and budgets. -/
theorem literal_cutoff {r : ℕ} (a : Fin r) (k h : ℕ) :
    (∃ t : Coloring (Fin r) h, call t = {a} ∧ count a t ≤ k+1) ↔ h ≤ height r k := by
  have hr : 0 < r := Nat.zero_lt_of_lt a.isLt
  have E := exact_singleton a h
  simp only [Fintype.card_fin] at E
  rw [← cutoff hr (value_law hr)]
  constructor
  · rintro ⟨t, ht, le⟩
    exact (E.1 t ht).trans le
  · intro le
    obtain ⟨t, ht, eq⟩ := E.2
    exact ⟨t, ht, eq.le.trans le⟩

theorem three_exactly {p : ℕ} (hp : 0 < p) (h : ℕ) :
    value (2*p) (by omega) h = 3 ↔ p < h ∧ 2*h ≤ 3*p+1 := by
  have two := le_two_iff hp (value_law (by omega : 0 < 2*p)) h
  have three := le_three_iff hp (value_law (by omega : 0 < 2*p)) h
  omega

theorem catalogue_witness {p : ℕ} (hp : 5 ≤ p) :
    p+1 < p+2 ∧ p+2 ≤ 2*p ∧ value (2*p) (by omega) (p+2) = 3 := by
  exact ⟨by omega, by omega, (three_exactly (by omega) _).2 ⟨by omega, by omega⟩⟩

end SupportBudgets
