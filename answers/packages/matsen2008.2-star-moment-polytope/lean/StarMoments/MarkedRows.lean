module

public import StarMoments.Radial
public import StarMoments.StepRows

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace StarMoments

variable {n : ℕ}

variable {R : Subsets n} {s : ℕ → ℝ} {a : Subsets n → Fin n} {k : ℕ}

theorem free_sdiff (R X : Subsets n) : Rᶜ ∩ X = X \ R := by
  ext i
  simp [and_comm]

theorem mark_parity (hr : Even R.card) (hs : oscillating s) (hk : Even k)
    (ht : tipLayer R Rᶜ (k+1) a (lastRow R Rᶜ (k+1) a)) :
    parityRows (marked R s k a) := by
  intro A hA
  have h1 := radial_parity hr hs.2.2.2.2.2.2 A hA
  have h2 := level_parity (disjoint_compl_right (a:=R)) (hr.add hk) A hA
  have h3 := level_parity (disjoint_compl_right (a:=R)) (hr.add
    (hk.add (show Even 2 from ⟨1,rfl⟩))) A hA
  have h4 := ht.2.1 A hA
  unfold pair at *
  simp only [marked,add_mul,sub_mul,mul_assoc,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,← Finset.mul_sum,h1,h2,h3,h4,mul_zero,sub_zero,add_zero]

theorem mark_before (ht : tipLayer R Rᶜ (k+1) a (lastRow R Rᶜ (k+1) a))
    (X : Subsets n) (hl : (X \ R).card < k) :
    marked R s k a X = radial R s X := by
  have hh := ht.2.2.1 X (by rw [free_sdiff]; omega)
  simp [marked,level,free_sdiff,hh,Nat.choose_eq_zero_of_lt hl,
    Nat.choose_eq_zero_of_lt (show (X \ R).card < k+2 by omega)]

theorem mark_zero (ht : tipLayer R Rᶜ (k+1) a (lastRow R Rᶜ (k+1) a))
    (X : Subsets n) (hl : (X \ R).card = k) :
    marked R s k a X = 0 := by
  have hh := ht.2.2.1 X (by rw [free_sdiff]; omega)
  unfold marked radial level
  split <;> simp [free_sdiff,hh,hl,Nat.choose_eq_zero_of_lt (show k < k+2 by omega)]

theorem mark_cancel (ht : tipLayer R Rᶜ (k+1) a (lastRow R Rᶜ (k+1) a))
    (hz : s (k+1) = 0) (X : Subsets n) (hr : R ⊆ X) (hl : (X \ R).card = k+1) :
    marked R s k a X = 0 := by
  have hh := ht.2.2.2 X (by rwa [free_sdiff])
  have hs' := Finset.Subset.trans (Finset.erase_subset (a (Rᶜ ∩ X)) R) hr
  rw [ite_eq_left hs'] at hh
  simp [marked,radial,level,hr,free_sdiff,hl,hh,hz,Nat.choose_succ_self_right]

theorem mark_nonneg (hs : oscillating s)
    (ht : tipLayer R Rᶜ (k+1) a (lastRow R Rᶜ (k+1) a))
    (hz : s (k+1) = 0) (X : Subsets n) : 0 ≤ marked R s k a X := by
  have hp := hs.2.1
  have hp' := mul_nonneg
    (mul_nonneg (hp k) (Nat.cast_nonneg (α:=ℝ) (k+1))) (ht.1 X)
  by_cases hr : R ⊆ X
  · by_cases h : (X \ R).card < k
    · simpa [mark_before ht X h,radial,hr] using hp (X \ R).card
    by_cases h0 : (X \ R).card = k
    · exact (mark_zero ht X h0).ge
    by_cases h1 : (X \ R).card = k+1
    · exact (mark_cancel ht hz X hr h1).ge
    let t := (X \ R).card
    have h2 : k+2 ≤ t := by unfold t; omega
    have hle : (t.choose k : ℝ) ≤ ((k+2).choose k : ℝ) * t.choose (k+2) := by
      exact_mod_cast (show t.choose k ≤ (k+2).choose k * t.choose (k+2) by
        rw [Nat.mul_comm, Nat.choose_mul (by omega)]
        exact Nat.le_mul_of_pos_right _ (Nat.choose_pos (by omega)))
    have hm := mul_le_mul_of_nonneg_left hle (hp k)
    rw [← mul_assoc] at hm
    simp only [marked,radial,level,ite_eq_left hr,free_sdiff]
    apply add_nonneg _ hp'
    unfold t at hm
    linarith [hp (X \ R).card]
  · simpa [marked,level,radial,hr] using hp'

/-- `lem:mark` Compensating the deleted size by a sum of marked monomials produces a nonnegative parity row. -/
theorem marked_layer (hr : Even R.card) (hs : oscillating s)
    (j : ℕ) (ha : ∀ T, a T ∈ R) : baseLayer R Rᶜ 0 (marked R s (4*j+2) a) := by
  have he : Even (4*j) := by rw [Nat.even_iff]; omega
  have ht := terminal_layer (disjoint_compl_right (a:=R)) (hr.add he) a ha
  have he' : Even (4*j+2) := by rw [Nat.even_iff]; omega
  refine ⟨mark_nonneg hs ht (hs.2.2.2.1 j),mark_parity hr hs he' ht,
    fun X hx => (Nat.not_lt_zero _ hx).elim,?_⟩
  intro X hX
  rw [free_sdiff] at hX
  rw [mark_before ht X (by omega),radial,hX,hs.1]

end StarMoments
