module
public import SiteFilter.Pattern
public import SiteFilter.Bellman
@[expose] public noncomputable section
namespace SiteFilter
open Finset

variable {S : Type} [DecidableEq S]

lemma cherry (a b x : S) :
    change a b + (if a = x ∨ b = x then 0 else 1) ≤ change a x + change b x := by
  unfold change
  grind

theorem minimum (a b c d : S) :
    (∀ x y, score a b c d ≤ steps a b c d x y) ∧
    ∃ x y, score a b c d = steps a b c d x y := by
  constructor
  · intro x y
    have h : (if a = c ∨ a = d ∨ b = c ∨ b = d then 0 else 1 : ℕ) ≤
        (if a = x ∨ b = x then 0 else 1) + change x y + (if c = y ∨ d = y then 0 else 1) := by
      unfold change
      grind
    unfold score steps
    have x' := cherry a b x
    have y' := cherry c d y
    omega
  by_cases e : a = c ∨ a = d ∨ b = c ∨ b = d
  · rcases e with e|e|e|e
    · exact ⟨a,a,by unfold score steps change; grind⟩
    · exact ⟨a,a,by unfold score steps change; grind⟩
    · exact ⟨b,b,by unfold score steps change; grind⟩
    exact ⟨b,b,by unfold score steps change; grind⟩
  exact ⟨a,c,by unfold score steps change;grind⟩

theorem contrast (a b c d : S) :
    score a b c d + supports a b c d = score a c b d + supports a c b d ∧
    score a b c d + supports a b c d = score a d b c + supports a d b c := by
  unfold score change supports
  grind

variable [Fintype S]

lemma paintEq (π : S → ℝ) (hs : ∑ i, π i = 1) (ok left right : Bool)
    (disjoint : ok = true → (!(left && right)) = true) :
    paint π ok left right =
    ((if ok && (left || right) then 1 else 0 : ℕ) : ℝ) * bound π +
    ((if ok && !(left || right) then 1 else 0 : ℕ) : ℝ) * pairMass π := by
  have e : ∑ i, ∑ j, pairTerm π i j = bound π := by
    exact sum_congr rfl (fun i _ => pair_sum π hs i)
  have s : ∑ i, ∑ j, (if i = j then 0 else π i * π j ^ 2) = bound π := by
    rw [sum_comm,← e]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    unfold pairTerm
    by_cases h : i = j
    · subst j;simp
    simp [h,Ne.symm h,mul_comm]
  cases ok
  · simp [paint]
  cases left <;> cases right
  · simp [paint,pairMass]
  · simpa [paint,pairTerm] using e
  · simpa [paint] using s
  simp at disjoint

theorem patternMass (π : S → ℝ) (hs : ∑ i, π i = 1) (c : Cuts) :
    paint π (firstCompatible c) (sameBlock c 0 2) (sameBlock c 1 3) +
    paint π (secondCompatible c) (sameBlock c 0 3) (sameBlock c 1 2) =
    conditionalWrong π c := by
  rw [paintEq π hs _ _ _ (compatible_wrong_pairs (c := c)).1,
    paintEq π hs _ _ _ (compatible_wrong_pairs (c := c)).2]
  unfold conditionalWrong threeBlockCount fourBlockCount firstPaired secondPaired
  rw [Nat.cast_add,Nat.cast_add]
  ring

end SiteFilter
