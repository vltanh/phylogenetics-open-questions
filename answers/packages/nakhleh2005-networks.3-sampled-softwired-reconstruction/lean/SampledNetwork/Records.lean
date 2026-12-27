module

public import SampledNetwork.Tail

set_option autoImplicit false

@[expose] public section

namespace SampledNetwork
open Relation Finset
open scoped Classical BigOperators

noncomputable section


variable {Ω W P : Type} [Fintype Ω] [DecidableEq W] [Fintype P] [DecidableEq P]
  {m b : ℕ} {w : Fin m → Ω → ℝ} {β : ℝ}


omit [Fintype P] [Fintype Ω] in
lemma rescued {R D : Fin m → Finset P} {a : Fin m → Ω} {z : Fin m → Ω → Prop}
    {p : P} (present : ∀ i, z i (a i) → p ∈ R i)
    (changes : changeCount R D ≤ b) (many : 2 * b < hits z a) : b < countIn D p := by
  let B := univ.filter fun i => R i ≠ D i
  let C := univ.filter fun i => p ∈ D i
  have sub : univ.filter (fun i => z i (a i)) ⊆ B ∪ C := by
    intro i hi
    have h := present i (mem_filter.mp hi).2
    by_cases e : R i = D i
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,e ▸ h⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,e⟩)
  have count : hits z a ≤ B.card + C.card := le_trans (card_le_card sub) (card_union_le B C)
  change B.card ≤ b at changes
  change b < C.card
  omega

lemma excluded {R D : Fin m → Finset P} {upper : Finset P}
    (clean : ∀ i, R i ⊆ upper) (changes : changeCount R D ≤ b) :
    recovered b D ⊆ upper := by
  intro p hp
  by_contra no
  apply not_lt.mpr (le_trans ?_ changes) (mem_filter.mp hp).2
  apply card_le_card
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro eq
  exact no (clean i (eq.symm ▸ (mem_filter.mp hi).2))

omit [DecidableEq W] in
lemma protocol (nonneg : ∀ i x, 0 ≤ w i x)
    (lower upper : Finset P) (A : Finset W)
    (event : W → Fin m → Ω → Prop) (record : Fin m → Ω → Finset P)
    (sound : ∀ i x, record i x ⊆ upper)
    (covered : ∀ p ∈ lower, ∃ z ∈ A, ∀ i x, event z i x → p ∈ record i x)
    (changed : (Fin m → Ω) → Fin m → Finset P)
    (budget : ∀ a, changeCount (fun i => record i (a i)) (changed a) ≤ b)
    (bad : Finset P → Prop) (ok : ∀ Q, lower ⊆ Q → Q ⊆ upper → ¬bad Q)
    {c : ℝ} (tails : ∀ z ∈ A, productMass w (fun a => hits (event z) a ≤ 2*b) ≤ c) :
    productMass w (fun a => bad (recovered b (changed a))) ≤ (A.card : ℝ) * c := by
  apply event_union A (fun z a => hits (event z) a ≤ 2*b)
    (fun a => prod_nonneg fun _ _ => nonneg _ _) _ tails
  intro a ha
  by_contra! none
  apply ok _ _ (excluded (fun i => sound i _) (budget a)) ha
  intro p hp
  obtain ⟨z,hz,showing⟩ := covered p hp
  exact mem_filter.mpr ⟨mem_univ _,rescued (fun i => showing i _) (budget a) (none z hz)⟩

omit [Fintype P] in
lemma unchanged (R : Fin m → Finset P) : changeCount R R ≤ 0 := by simp [changeCount]

namespace Proof

/-- Theorem `thm:witness`. Independent records recover a support covered by frequent events. -/
theorem witness_union_bound {Ω W P : Type} [Fintype Ω] [DecidableEq W]
    [Fintype P] [DecidableEq P] {m : ℕ}
    (w : Fin m → Ω → ℝ) (β : ℝ) (hβ : 0 < β ∧ β ≤ 1)
    (nonneg : ∀ i x, 0 ≤ w i x) (total : ∀ i, (∑ x, w i x) = 1)
    (target : Finset P) (witnesses : Finset W)
    (event : W → Fin m → Ω → Prop) (record : Fin m → Ω → Finset P)
    (no_false : ∀ i x, record i x ⊆ target)
    (minmass : ∀ z ∈ witnesses, ∀ i, β ≤ eventMass (w i) (event z i))
    (covered : ∀ p ∈ target, ∃ z ∈ witnesses, ∀ i x, event z i x → p ∈ record i x) :
    productMass w (fun sample => recovered 0 (fun i => record i (sample i)) ≠ target)
      ≤ (witnesses.card : ℝ) * Real.exp (-(m : ℝ) * β) := by
  obtain ⟨_,_⟩ := hβ
  exact protocol nonneg target target witnesses event record no_false covered
    (fun a i => record i (a i)) (fun _ => unchanged _) (· ≠ target)
    (fun _ lo up => not_not.mpr (Subset.antisymm up lo)) (fun z hz =>
      clean_tail _ nonneg total (minmass z hz))

/-- Theorem `thm:replacement`. A count threshold tolerates adaptive replacement of entire records. -/
theorem witness_replacement_bound {Ω W P : Type} [Fintype Ω] [DecidableEq W]
    [Fintype P] [DecidableEq P] {m : ℕ}
    (w : Fin m → Ω → ℝ) (β : ℝ) (hβ : 0 < β ∧ β ≤ 1)
    (nonneg : ∀ i x, 0 ≤ w i x) (total : ∀ i, (∑ x, w i x) = 1)
    (target : Finset P) (witnesses : Finset W)
    (event : W → Fin m → Ω → Prop) (record : Fin m → Ω → Finset P)
    (no_false : ∀ i x, record i x ⊆ target)
    (minmass : ∀ z ∈ witnesses, ∀ i, β ≤ eventMass (w i) (event z i))
    (covered : ∀ p ∈ target, ∃ z ∈ witnesses, ∀ i x, event z i x → p ∈ record i x)
    (changed : (Fin m → Ω) → Fin m → Finset P) (b : ℕ)
    (at_most : ∀ sample, changeCount (fun i => record i (sample i)) (changed sample) ≤ b)
    (margin : 2 * (b : ℝ) < (m : ℝ) * β) :
    productMass w (fun sample => recovered b (changed sample) ≠ target)
      ≤ (witnesses.card : ℝ) *
        Real.exp (-((m : ℝ) * β - 2 * (b : ℝ)) ^ 2 / (2 * (m : ℝ) * β)) := by
  exact protocol nonneg target target witnesses event record no_false covered changed at_most
    (· ≠ target) (fun _ lo up => not_not.mpr (Subset.antisymm up lo)) (fun z hz =>
      tilted_tail _ hβ.1 nonneg total (minmass z hz) margin)

end Proof

end

end SampledNetwork
