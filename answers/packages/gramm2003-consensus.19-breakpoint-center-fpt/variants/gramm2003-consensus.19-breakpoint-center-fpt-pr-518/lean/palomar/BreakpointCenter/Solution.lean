import BreakpointCenter.Proof

namespace BreakpointCenterChallenge
open BreakpointCenter
variable {α : Type*} [DecidableEq α]

theorem counting (R I C : Finset α) :
    dist I C + ((R \ I) ∩ (R \ C)).card +
      ((I \ R) ∩ (C \ R)).card =
    (I \ R).card + (R \ C).card := by
  exact BreakpointCenter.counting R I C

theorem balance (R C : Finset α) (h : R.card = C.card) :
    (R \ C).card = (C \ R).card := by
  exact BreakpointCenter.balance R C h

theorem progress (R I C T : Finset α) (d : ℕ)
    (hm : (R \ C).card ≤ (R \ T).card)
    (ht : dist I T ≤ d) (hc : d < dist I C) :
    (∃ e ∈ (R \ I) \ (R \ C), e ∈ R \ T) ∨
    (∃ e ∈ (I \ R) \ (C \ R), e ∈ T \ R) := by
  exact BreakpointCenter.progress R I C T d hm ht hc

theorem branch_bound (R I C : Finset α) (d : ℕ)
    (heq : R.card = I.card) (h : (R \ I).card ≤ 2*d) :
    ((R \ I) \ (R \ C)).card + ((I \ R) \ (C \ R)).card ≤ 4*d := by
  exact BreakpointCenter.branch_bound R I C d heq h

theorem search_sound {R : Finset α} {d : ℕ} {legal : Finset α → Prop}
    {inputs : Finset (Finset α)} {O : Oracle R d legal}
    {V : Violator inputs d} {fuel : ℕ} {D A : Finset α}
    (h : Accepted R d legal inputs O V fuel D A) :
    ∃ C, legal C ∧ IsCenter inputs d C := by
  exact BreakpointCenter.search_sound h

theorem search_complete {R : Finset α} {d : ℕ} {legal : Finset α → Prop}
    {inputs : Finset (Finset α)} (O : Oracle R d legal) (V : Violator inputs d)
    {T : Finset α} (hcenter : IsCenter inputs d T) (fuel : ℕ)
    {D A : Finset α} (ht : Local R d legal D A T)
    (hbudget : 2*d ≤ fuel + D.card + A.card) :
    Accepted R d legal inputs O V fuel D A := by
  exact BreakpointCenter.search_complete O V hcenter fuel ht hbudget

theorem search_correct {R : Finset α} {d : ℕ} {legal : Finset α → Prop}
    {inputs : Finset (Finset α)} (O : Oracle R d legal) (V : Violator inputs d)
    (hr : R ∈ inputs) (hcard : ∀ T, legal T → T.card = R.card) :
    Accepted R d legal inputs O V (2*d) ∅ ∅ ↔
      ∃ T, legal T ∧ IsCenter inputs d T := by
  exact BreakpointCenter.search_correct O V hr hcard

theorem rank_compression (m d t : ℕ) (S : Finset ℕ) (f : ℕ → ℕ)
    (ht : t ≤ d) (hbound : ∀ i, i < t → f i < m)
    (hmono : ∀ i j, i < j → j < t → f i < f j) :
    ∃ g : ℕ → ℕ,
      (∀ i j, i < j → j < t → g i < g j) ∧
      (∀ i, i < t → g i < m ∧ Representative S d (g i)) ∧
      (∀ i, i < t → f i ∈ S → g i = f i) := by
  exact BreakpointCenter.rank_compression m d t S f ht hbound hmono

theorem preserve_forced_joins (t : ℕ) (S : Finset ℕ) (f g : ℕ → ℕ)
    (P : Pattern) (A : Finset Edge)
    (hrank : ∀ E ∈ P, ∀ p ∈ E, p.1 < t)
    (hmarked : ∀ E ∈ A, ∀ p ∈ E, p.1 ∈ S)
    (hfix : ∀ i, i < t → f i ∈ S → g i = f i)
    (ha : A ⊆ decode f P) : A ⊆ decode g P := by
  exact BreakpointCenter.preserve_forced_joins t S f g P A hrank hmarked hfix ha

end BreakpointCenterChallenge
