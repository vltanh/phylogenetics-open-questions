module

public import Discordance.Ranges

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset

namespace Discordance.Proof

variable {I J H Y I' H' : Type*} [Fintype Y] [Fintype H]
    [Fintype I'] [DecidableEq I'] [Fintype H']
    [Fintype I] [DecidableEq I] [Fintype J]

lemma conditional_joint (a : I → J → ℝ) (ha : ∀ i j, 0 ≤ a i j)
    (D : Finset Y) (g K : History I H Y) (hk : valid K)
    (hg : ∀ B h y, 0 ≤ g B h y ∧ g B h y ≤ 1)
    (t : J → ℝ) (ht : ∀ j, 0 ≤ t j) :
    attribution a D g K t * (∑ y ∈ D, dataLaw a K t y) = responseAt a (marked D g K) t := by
  by_cases hd : 0 < ∑ y ∈ D, dataLaw a K t y
  · exact (attribution_law a ha D g K hk hg t ht hd).2
  · obtain ⟨hn, hu⟩ := marked_bounds a ha D g K hk hg t ht
    rw [selected_data] at hu
    rw [le_antisymm (not_lt.mp hd) (hn.trans hu), mul_zero]
    exact le_antisymm hn (hu.trans (not_lt.mp hd))

/-- `thm:posterior` Conditional reports agree whenever defined exactly when marked spectra agree. -/
theorem posterior_match (a : I → J → ℝ) (ha : ∀ i j, 0 ≤ a i j)
    (K : History I H Y) (hk : valid K)
    (b : I' → J → ℝ) (hb : ∀ i j, 0 ≤ b i j) (L : History I' H' Y) (hl : valid L)
    (hm : matchesData a K b L) (D : Finset Y) (g : History I H Y) (g' : History I' H' Y)
    (hg : ∀ B h y, 0 ≤ g B h y ∧ g B h y ≤ 1)
    (hg' : ∀ B h y, 0 ≤ g' B h y ∧ g' B h y ≤ 1) :
    (∀ t, (∀ j, 0 ≤ t j) → (0 < ∑ y ∈ D, dataLaw a K t y) →
      attribution a D g K t = attribution b D g' L t) ↔
    spectrum (survival a) (marked D g K) = spectrum (survival b) (marked D g' L) := by
  rw [← panel_match, ← panel_cutoff, real_cutoff]
  constructor
  · intro h t ht
    rw [← conditional_joint a ha D g K hk hg t ht, ← conditional_joint b hb D g' L hl hg' t ht,
      ← (matches_law _ _ _ _).mp hm t ht]
    rcases eq_or_lt_of_le (sum_nonneg (s := D) (fun y _ => (observation_law a ha K hk t ht).1 y))
      with he | hp
    · rw [← he, mul_zero, mul_zero]
    · rw [h t ht hp]
  · intro h t ht _
    unfold attribution
    rw [h t ht, selected_data, denominator_fixed a K b L hm D t ht]

end Discordance.Proof
