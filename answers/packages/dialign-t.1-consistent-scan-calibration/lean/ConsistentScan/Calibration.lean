import Mathlib

namespace ConsistentScan

open scoped BigOperators Classical

variable {Ω I : Type*} [Fintype Ω] [Fintype I]

/-- Finite rational event mass; no independence of the events is assumed. -/
noncomputable def eventMass (w : Ω → ℚ) (P : Ω → Prop) : ℚ := by
  classical
  exact ∑ x, if P x then w x else 0

noncomputable def tail (w : Ω → ℚ) (score : Ω → ℤ) (t : ℤ) : ℚ :=
  eventMass w (fun x => t ≤ score x)

theorem eventMass_nonneg (w : Ω → ℚ) (hw : ∀ x, 0 ≤ w x) (P : Ω → Prop) :
    0 ≤ eventMass w P := by
  classical
  apply Finset.sum_nonneg
  intro x _
  split_ifs <;> simp_all

theorem eventMass_mono (w : Ω → ℚ) (hw : ∀ x, 0 ≤ w x)
    (P Q : Ω → Prop) (h : ∀ x, P x → Q x) : eventMass w P ≤ eventMass w Q := by
  classical
  apply Finset.sum_le_sum
  intro x _
  by_cases hp : P x <;> by_cases hq : Q x <;> simp_all

/-- The upper tail evaluated at its own observation is super-uniform.
The proof includes ties and discrete scores. -/
theorem tail_superuniform (w : Ω → ℚ) (hw : ∀ x, 0 ≤ w x)
    (score : Ω → ℤ) (a : ℚ) (ha : 0 ≤ a) :
    eventMass w (fun x => tail w score (score x) ≤ a) ≤ a := by
  classical
  let S : Finset Ω := Finset.univ.filter (fun x => tail w score (score x) ≤ a)
  by_cases hS : S.Nonempty
  · obtain ⟨x, hx, hmin⟩ := S.exists_min_image score hS
    have hx' : tail w score (score x) ≤ a := (Finset.mem_filter.mp hx).2
    calc
      eventMass w (fun y => tail w score (score y) ≤ a)
          ≤ tail w score (score x) := by
            apply eventMass_mono w hw
            intro y hy
            exact hmin y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩)
      _ ≤ a := hx'
  · have hall : ∀ x, ¬ tail w score (score x) ≤ a := by
      intro x hx
      exact hS ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
    simpa [eventMass, hall] using ha

/-- Finite union bound, with arbitrary dependence among candidate placements. -/
theorem eventMass_union_le (w : Ω → ℚ) (hw : ∀ x, 0 ≤ w x)
    (P : I → Ω → Prop) :
    eventMass w (fun x => ∃ i, P i x) ≤ ∑ i, eventMass w (P i) := by
  classical
  unfold eventMass
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x _
  by_cases h : ∃ i, P i x
  · obtain ⟨i, hi⟩ := h
    have hex : ∃ j, P j x := ⟨i, hi⟩
    rw [if_pos hex]
    have hs := Finset.single_le_sum
      (fun j (_ : j ∈ (Finset.univ : Finset I)) =>
        show (0 : ℚ) ≤ if P j x then w x else 0 by split_ifs <;> simp_all)
      (Finset.mem_univ i)
    simpa only [if_pos hi] using hs
  · have hall : ∀ i, ¬ P i x := not_exists.mp h
    simp [h, hall]

/-- A fixed catalogue of candidate statistics can be searched adaptively.
The only restriction is a data-independent nonnegative budget of total at most one. -/
theorem weighted_tail_union (w : Ω → ℚ) (hw : ∀ x, 0 ≤ w x)
    (score : I → Ω → ℤ) (budget : I → ℚ)
    (hb : ∀ i, 0 ≤ budget i) (hsum : ∑ i, budget i ≤ 1)
    (a : ℚ) (ha : 0 ≤ a) :
    eventMass w (fun x => ∃ i, tail w (score i) (score i x) ≤ a * budget i) ≤ a := by
  calc
    eventMass w (fun x => ∃ i, tail w (score i) (score i x) ≤ a * budget i)
        ≤ ∑ i, eventMass w (fun x => tail w (score i) (score i x) ≤ a * budget i) :=
          eventMass_union_le w hw _
    _ ≤ ∑ i, a * budget i := by
      apply Finset.sum_le_sum
      intro i _
      exact tail_superuniform w hw (score i) _ (mul_nonneg ha (hb i))
    _ = a * ∑ i, budget i := by rw [Finset.mul_sum]
    _ ≤ a := by nlinarith

theorem adjusted_le_iff (N p q a : ℚ) (hN : 0 < N) (hp : 0 < p) :
    N * q / p ≤ a ↔ q ≤ a * (p / N) := by
  have hr : a * (p / N) = (a * p) / N := by ring
  rw [hr, div_le_iff₀ hp, le_div_iff₀ hN]
  rw [mul_comm q N]

variable {S : Type*} [Fintype S] {E : S → Type*}
    [∀ s, Fintype (E s)] [∀ s, Nonempty (E s)]

/-- The exact number of placements supplies the within-shape multiplicity budget. -/
theorem placement_budget_sum (prior : S → ℚ) :
    (∑ z : Sigma E, prior z.1 / Fintype.card (E z.1)) = ∑ s, prior s := by
  classical
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro s _
  have hn : (Fintype.card (E s) : ℚ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (E s) ≠ 0)
  change (∑ _ : E s, prior s / (Fintype.card (E s) : ℚ)) = prior s
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm, div_mul_cancel₀ _ hn]

/-- Source-independent calibration theorem, applied later to literal fragment
placements and their actual full-sequence null scores. It never assumes the
chosen shape, its placement, or the observed threshold is independent of data. -/
theorem scan_catalogue_bound (w : Ω → ℚ) (hw : ∀ x, 0 ≤ w x)
    (score : (s : S) → E s → Ω → ℤ) (prior : S → ℚ)
    (hp : ∀ s, 0 < prior s) (hsum : ∑ s, prior s ≤ 1)
    (a : ℚ) (ha : 0 ≤ a) :
    eventMass w (fun x => ∃ s e,
      (Fintype.card (E s) : ℚ) * tail w (score s e) (score s e x) / prior s ≤ a) ≤ a := by
  classical
  let budget : Sigma E → ℚ := fun z => prior z.1 / Fintype.card (E z.1)
  have hbudget : ∀ z, 0 ≤ budget z := by
    intro z
    exact div_nonneg (hp z.1).le (by positivity)
  have htotal : ∑ z, budget z ≤ 1 := by
    simpa only [budget, placement_budget_sum] using hsum
  have hg := weighted_tail_union w hw (fun z : Sigma E => score z.1 z.2)
    budget hbudget htotal a ha
  apply le_trans (eventMass_mono w hw _ _ ?_) hg
  intro x hx
  obtain ⟨s, e, he⟩ := hx
  refine ⟨⟨s, e⟩, ?_⟩
  exact (adjusted_le_iff _ _ _ _ (by positivity) (hp s)).mp he

/-- Clipping the adjusted ratio at one leaves every nontrivial rejection event unchanged. -/
theorem clipped_rejection (r a : ℚ) (ha : a < 1) : min 1 r ≤ a ↔ r ≤ a := by
  rw [min_le_iff]
  simp [not_le.mpr ha]

end ConsistentScan
