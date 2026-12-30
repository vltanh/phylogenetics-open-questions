module

public import RTDMosaic.Visibility

@[expose] public section

noncomputable section
open Finset

namespace RTDMosaic

variable {A : Type*} [DecidableEq A]

/-- `prop:dense` One mismatched slot can affect only its incident boundaries. -/
theorem switches_lipschitz (n : ℕ) (z y : ℕ → A) :
    (switches n z).card ≤ (switches n y).card + 2 * (mismatches n z y).card := by
  let s := mismatches n z y
  have hsub : switches n z ⊆ switches n y ∪ (s ∪ s.image Nat.succ) := by
    intro b hb
    obtain ⟨⟨h₁,h₂⟩,hn⟩ := (mem_switches _ _ _).mp hb
    rw [mem_union,mem_union]
    by_cases h : z b = y b
    · by_cases h' : z (b-1) = y (b-1)
      · rw [h,h'] at hn
        exact Or.inl ((mem_switches n y _).mpr ⟨⟨h₁,h₂⟩,hn⟩)
      · exact Or.inr (Or.inr (mem_image.mpr
          ⟨b-1,mem_filter.mpr ⟨mem_range.mpr (by omega),h'⟩,by omega⟩))
    · exact Or.inr (Or.inl (mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩))
  have hl := (card_le_card hsub).trans (card_union_le _ _)
  have hi := card_union_le s (s.image Nat.succ)
  have hm : #(s.image Nat.succ) ≤ #s := card_image_le
  change _ ≤ _ + 2 * #s
  omega

/-- `prop:dense` A margin larger than twice the switch penalty controls dense changes. -/
theorem dense_stability [Fintype A] [Nonempty A] (c : ℕ → A → ℝ) (τ : ℝ)
    (hτ : 0 ≤ τ) (n : ℕ) (z : ℕ → A) (γ B ε : ℝ)
    (h : Advantage c n z γ B) (y : ℕ → A)
    (hfit : objective c τ n y ≤ best (bellman c τ n) + ε) :
    (γ - 2*τ) * (mismatches n z y).card ≤ B + ε := by
  have hsw : ((switches n z).card : ℝ) ≤
      ((switches n y).card : ℝ) + 2 * (mismatches n z y).card := by
    exact_mod_cast switches_lipschitz n z y
  have hcost := (optimum c τ hτ n).1 z
  unfold objective at hfit hcost
  linarith [mul_le_mul_of_nonneg_left hsw hτ,margin_sum c n z γ B h y]

/-- `prop:dense` A sufficiently small total loss budget forces exact recovery. -/
theorem dense_exact [Fintype A] [Nonempty A] (c : ℕ → A → ℝ) (τ : ℝ)
    (hτ : 0 ≤ τ) (n : ℕ) (z : ℕ → A) (γ B ε : ℝ)
    (h : Advantage c n z γ B) (y : ℕ → A)
    (hfit : objective c τ n y ≤ best (bellman c τ n) + ε)
    (hgap : 2*τ < γ) (hbudget : B + ε < γ - 2*τ) :
    ∀ i ≤ n, y i = z i := by
  intro i hi
  by_contra hn
  have hcnt : 1 ≤ (mismatches n z y).card := one_le_card.mpr ⟨i,mem_filter.mpr
    ⟨mem_range.mpr (by omega),Ne.symm hn⟩⟩
  have hbig : (1:ℝ) ≤ (mismatches n z y).card := by exact_mod_cast hcnt
  have hfit' := dense_stability c τ hτ n z γ B ε h y hfit
  linarith [mul_le_mul_of_nonneg_left hbig (sub_nonneg.mpr hgap.le)]

omit [DecidableEq A] in
theorem local_advantage (panel : Finset DNA) (query : ℕ → DNA) (ref : A → DNA) (n : ℕ)
    (z : ℕ → A) (γ : ℝ)
    (hm : ∀ i ≤ n, discrepancy panel (query i) (ref (z i)) = 0)
    (hd : ∀ i ≤ n, ∀ a, z i ≠ a → γ ≤ discrepancy panel (query i) (ref a)) :
    Advantage (localLoss panel query ref) n z γ 0 := by
  refine ⟨fun _ => 0,fun _ _ => le_rfl,by simp,?_⟩
  intro i hi a ha
  rw [localLoss,localLoss,hm i hi,zero_add,add_zero]
  exact hd i hi a ha

end RTDMosaic
