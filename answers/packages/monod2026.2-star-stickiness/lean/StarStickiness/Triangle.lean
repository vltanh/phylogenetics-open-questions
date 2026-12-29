module

public import StarStickiness.Orbit

@[expose] public noncomputable section

namespace StarStickinessDraft

open Finset Filter
open scoped BigOperators Topology Classical

variable {X : Type*} [DecidableEq X]

theorem mixed_incident (w : Finset (LeafPair X)) (he : w.Nonempty)
    (hf : ∃ e, e ∉ w) :
    ∃ a b c, ∃ hab : a ≠ b, ∃ hac : a ≠ c, ∃ _hbc : b ≠ c,
      pairOf a b hab ∈ w ∧ pairOf a c hac ∉ w := by
  by_contra hn
  have spread {a b c} {hab : a ≠ b} (hac : a ≠ c)
      (h : pairOf a b hab ∈ w) : pairOf a c hac ∈ w := by
    by_cases hbc : b = c
    · subst c
      exact h
    exact by_contra fun hc => hn ⟨a,b,c,hab,hac,hbc,h,hc⟩
  obtain ⟨e,h⟩ := he
  obtain ⟨a,b,hab,rfl⟩ := pair_rep e
  obtain ⟨f,hf⟩ := hf
  obtain ⟨c,d,hcd,rfl⟩ := pair_rep f
  apply hf
  by_cases hac : a = c
  · subst a
    exact spread hcd h
  have h' := spread hac h
  rw [pair_flip hac] at h'
  exact spread hcd h'

variable [Fintype X]

theorem other_max [Nonempty (LeafPair X)] {y : LeafPair X → ℝ} (hy : Ultra y)
    (a b c : X) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : pairOf a c hac ∈ MaximumSet y) :
    pairOf a b hab ∈ MaximumSet y ∨ pairOf b c hbc ∈ MaximumSet y := by
  have hh := hy a b c hab hac hbc
  rw [mem_max.mp h] at hh
  exact (le_max_iff.mp hh).imp
    (fun h' => mem_max.mpr ((le_hi _ _).antisymm h'))
    (fun h' => mem_max.mpr ((le_hi _ _).antisymm h'))

theorem minority_pair (w : Finset (LeafPair X)) (he : w.Nonempty) (hf : w ≠ univ) :
    ∃ t : LeafPair X, ∀ y : LeafPair X → ℝ, Ultra y → t ∈ MaximumSet y →
      (MaximumSet y ∩ w).Nonempty ∧ ¬ MaximumSet y ⊆ w := by
  obtain ⟨e,-,he'⟩ := not_subset.mp fun h => hf (Subset.antisymm (subset_univ _) h)
  have : Nonempty (LeafPair X) := ⟨e⟩
  obtain ⟨a,b,c,hab,hac,hbc,hin,hout⟩ := mixed_incident w he ⟨e,he'⟩
  by_cases h : pairOf b c hbc ∈ w
  · refine ⟨pairOf a c hac,fun y hy he => ⟨?_,fun hs => hout (hs he)⟩⟩
    rcases other_max hy a b c hab hac hbc he with h₁|h₂
    · exact ⟨_,mem_inter.mpr ⟨h₁,hin⟩⟩
    exact ⟨_,mem_inter.mpr ⟨h₂,h⟩⟩
  refine ⟨pairOf a b hab,fun y hy he => ⟨⟨_,mem_inter.mpr ⟨he,hin⟩⟩,fun hs => ?_⟩⟩
  have hor := other_max hy a c b hac hab hbc.symm he
  rw [pair_flip hbc.symm] at hor
  exact hor.elim (fun he' => hout (hs he')) (fun he' => h (hs he'))

theorem count_positive {E : Type*} [DecidableEq E] {s w : Finset E} {t : E}
    (h : t ∈ s → (s ∩ w).Nonempty ∧ ¬ s ⊆ w) :
    ((s ∩ w).card : ℝ) + bit (t ∈ s) ≤ s.card * bit (s ∩ w).Nonempty := by
  by_cases ht : t ∈ s
  · obtain ⟨he,hf⟩ := h ht
    have hc : (s ∩ w).card < s.card := card_lt_card ⟨inter_subset_left,
      fun h' => hf (h'.trans inter_subset_right)⟩
    rw [bit_eq,bit_eq,ite_eq_left ht,ite_eq_left he,mul_one]
    exact_mod_cast hc
  rw [bit_eq,bit_eq,ite_eq_right ht,add_zero]
  split
  · rw [mul_one]
    exact_mod_cast card_le_card (show s ∩ w ⊆ s from inter_subset_left)
  rename_i hn
  simp [not_nonempty_iff_eq_empty.mp hn]

theorem count_negative {E : Type*} [DecidableEq E] (s w : Finset E) :
    s.card * bit (s ⊆ w) ≤ ((s ∩ w).card : ℝ) := by
  rw [bit_eq]
  split
  · rename_i h
    rw [inter_eq_left.mpr h,mul_one]
  simp

theorem minimum_average [Nonempty (LeafPair X)] (w : Finset (LeafPair X)) (y : LeafPair X → ℝ) :
    (Fintype.card (LeafPair X) : ℝ) *
      (∑ p : Equiv.Perm X, bit (MinimumSet (relabel p y) ⊆ w)) ≤
      (Fintype.card (Equiv.Perm X) : ℝ) * w.card := by
  obtain ⟨hcard,-,hinter⟩ := orbit_counts _ _ (min_relabel y)
  have h (p : Equiv.Perm X) := count_negative (MinimumSet (relabel p y)) w
  have ht := sum_le_sum (fun p (_ : p ∈ univ) => h p)
  simp_rw [hcard,← mul_sum] at ht
  have hm := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) (Fintype.card (LeafPair X)))
  rw [hinter w] at hm
  have hp : 0 < ((MinimumSet y).card : ℝ) := by exact_mod_cast card_pos.mpr (min_ne y)
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith

theorem maximum_average [Nonempty (LeafPair X)] (w : Finset (LeafPair X))
    (he : w.Nonempty) (hf : w ≠ univ) (y : LeafPair X → ℝ) (hy : Ultra y) :
    (Fintype.card (Equiv.Perm X) : ℝ) * (w.card + 1 : ℝ) ≤
      (Fintype.card (LeafPair X) : ℝ) *
      (∑ p : Equiv.Perm X, bit (MaximumSet (relabel p y) ∩ w).Nonempty) := by
  obtain ⟨t,ht⟩ := minority_pair w he hf
  obtain ⟨hcard,horbit,hinter⟩ := orbit_counts _ _ (max_relabel y)
  have hs := sum_le_sum (fun p (_ : p ∈ univ) => count_positive (ht _ (ultra_relabel hy p)))
  simp_rw [hcard,sum_add_distrib,← mul_sum] at hs
  have hm := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) (Fintype.card (LeafPair X)))
  rw [mul_add,hinter w,horbit t] at hm
  have hp : 0 < ((MaximumSet y).card : ℝ) := by exact_mod_cast card_pos.mpr (max_ne y)
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith

theorem orbit_cut [Nonempty (LeafPair X)] (w : Finset (LeafPair X))
    (he : w.Nonempty) (hf : w ≠ univ) (y : LeafPair X → ℝ) (hy : Ultra y) :
    (Fintype.card (Equiv.Perm X) : ℝ) ≤ (Fintype.card (LeafPair X) : ℝ) *
      (∑ p : Equiv.Perm X, RayDifference (relabel p y) w) := by
  have ha := minimum_average w y
  have hb := maximum_average w he hf y hy
  simp only [bit_eq] at ha hb
  unfold RayDifference
  rw [sum_sub_distrib]
  linarith

theorem orbit_slope [Nonempty (LeafPair X)] (w : Finset (LeafPair X))
    (he : w.Nonempty) (hf : w ≠ univ) (y : LeafPair X → ℝ) (hy : Ultra y) :
    (Fintype.card (Equiv.Perm X) : ℝ) * Radius y / Fintype.card (LeafPair X) ≤
      SampleSlope (fun _ => 1) (fun p : Equiv.Perm X => relabel p y) w := by
  have hp : 0 < (Fintype.card (LeafPair X) : ℝ) := by positivity
  apply (div_le_iff₀ hp).mpr
  simp only [SampleSlope,radius_relabel,one_mul,← mul_sum]
  linarith [mul_le_mul_of_nonneg_right (orbit_cut w he hf y hy) (radius_nn y)]

theorem orbit_margin [Nonempty (LeafPair X)] (y : LeafPair X → ℝ) (hy : Ultra y)
    (u : LeafPair X → ℝ) :
    (Fintype.card (Equiv.Perm X) : ℝ) * Radius y ^ 2 +
      2 * (Fintype.card (Equiv.Perm X) * Radius y / Fintype.card (LeafPair X)) * Radius u ≤
      ∑ p : Equiv.Perm X, Radius (fun e => u e - relabel p y e) ^ 2 := by
  have h := ambient_margin (fun _ => 1) (fun p : Equiv.Perm X => relabel p y)
    (fun _ => zero_le_one) _ (fun w he hf => orbit_slope w he hf y hy) u
  rw [loss_zero] at h
  simpa [SampleLoss,radius_relabel] using h

end StarStickinessDraft
