module

public import StarMoments.CFNDefs
public import StarMoments.Walsh

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace StarMoments

variable {n : ℕ}

theorem sum_site (z y : Site n) :
    (∑ A, character A z * character A y) = if z = y then (2 : ℝ)^n else 0 := by
  calc
    _ = ∏ i, (realSign (z i) * realSign (y i) + 1) := by
      simp only [Finset.prod_add_one, Finset.powerset_univ, Finset.prod_mul_distrib,
        character_as_product]
    _ = _ := by
      by_cases h : z = y
      · subst z
        norm_num [realSign_sq]
      · rw [ite_eq_right h]
        have hi : ∃ i, z i ≠ y i := by
          by_contra! he
          exact h (funext he)
        obtain ⟨i,hi⟩ := hi
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        cases hz : z i <;> cases hy : y i <;> simp [realSign,hz,hy] at *

/-- `lem:walsh` The inverse sign transform recovers the site table. -/
theorem reconstruct (p : Table n) (z : Site n) :
    (∑ A, fourier p A * character A z) / (2:ℝ)^n = p z := by
  simp only [fourier,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,sum_site]
  simp

theorem fourier_injective (n : ℕ) : Function.Injective (fourier (n := n)) := by
  intro p q he
  funext z
  rw [← reconstruct p z, ← reconstruct q z,he]

theorem channel_transform (θ : Fin n → ℝ) (b : Bool) (A : Subsets n) :
    fourier (channel θ b) A = realSign b ^ A.card * ∏ i ∈ A, θ i := by
  let f (i : Fin n) (x : Bool) :=
    ((1 + realSign b * θ i * realSign x) / 2) * (if i ∈ A then realSign x else 1)
  calc
    _ = ∑ z : Site n, ∏ i, f i (z i) := by
      simp only [f,fourier,channel,character,Finset.prod_mul_distrib]
    _ = ∏ i, ∑ x, f i x := (Fintype.prod_sum f).symm
    _ = ∏ i, if i ∈ A then realSign b * θ i else 1 := by
      apply Finset.prod_congr rfl
      intro i _
      rw [Fintype.sum_bool]
      by_cases hi : i ∈ A <;> simp [f,hi,realSign] <;> ring
    _ = _ := by simp [Finset.prod_mul_distrib]

/-- `prop:model` Star branch products give the even Fourier monomials. -/
theorem site_transform (θ : Fin n → ℝ) (A : Subsets n) :
    fourier (starTable θ) A = if Even A.card then ∏ i ∈ A, θ i else 0 := by
  unfold starTable
  rw [fourier_div,fourier_add,channel_transform,channel_transform]
  by_cases he : Even A.card
  · simp [realSign,he.neg_one_pow,he]
  · have ho := Nat.not_even_iff_odd.mp he
    simp [realSign,ho.neg_one_pow,ho]

theorem site_law {θ : Fin n → ℝ} (h : parameter θ) : law (starTable θ) := by
  constructor
  · intro z
    have hb (b : Bool) : 0 ≤ channel θ b z := by
      apply Finset.prod_nonneg
      intro i _
      cases b <;> cases hz : z i <;> simp [realSign] <;> linarith [(h i).1,(h i).2]
    exact div_nonneg (add_nonneg (hb _) (hb _)) (by norm_num)
  · simpa [fourier] using site_transform θ ∅

theorem endpoint_transform (S : Subsets n) :
    fourier (starTable (endpoint S)) = endpointProfile S := by
  funext A
  rw [site_transform]
  have h : (∀ i ∈ A, i ∈ S) ↔ A ⊆ S := ⟨fun h _ => h _,fun h _ hi => h hi⟩
  simp [endpoint,endpointProfile,Finset.prod_boole,h]

theorem bernoulli_nonneg {θ : Fin n → ℝ} (h : parameter θ) (S : Subsets n) :
    0 ≤ bernoulli θ S := by
  exact mul_nonneg (Finset.prod_nonneg (fun i _ => (h i).1))
    (Finset.prod_nonneg (fun i _ => sub_nonneg.mpr (h i).2))

theorem bernoulli_upper (θ : Fin n → ℝ) (A : Subsets n) :
    upper (bernoulli θ) A = ∏ i ∈ A, θ i := by
  let g (i : Fin n) : ℝ := if i ∈ A then 0 else 1 - θ i
  have ha (i) : θ i + g i = if i ∈ A then θ i else 1 := by
    by_cases hi : i ∈ A <;> simp [g,hi]
  calc
    _ = ∏ i, (θ i + g i) := by
      rw [Finset.prod_add,Finset.powerset_univ]
      apply Finset.sum_congr rfl
      intro S _
      by_cases h : A ⊆ S
      · unfold bernoulli
        rw [show contains S A = 1 by simp [contains,h],mul_one]
        congr 1
        apply Finset.prod_congr rfl
        intro i hi
        have hin : i ∉ A := fun h' => (Finset.mem_sdiff.mp hi).2 (h h')
        simp [g,hin]
      · obtain ⟨i,hi,hin⟩ := Finset.not_subset.mp h
        have hz : (∏ j ∈ Finset.univ \ S, g j) = 0 :=
          Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i,hin⟩) (by simp [g,hi])
        simp [contains,h,hz]
    _ = _ := by simp [ha]

theorem bernoulli_total (θ : Fin n → ℝ) : ∑ S, bernoulli θ S = 1 := by
  simpa [upper,contains] using bernoulli_upper θ ∅

/-- `prop:model` Independent retention expands a star into endpoints. -/
theorem bernoulli_table (θ : Fin n → ℝ) :
    fourier (starTable θ) = endpointSum (bernoulli θ) := by
  funext A
  rw [site_transform,← bernoulli_upper]
  by_cases he : Even A.card
  · rw [ite_eq_left he]
    simp [endpointSum,endpointProfile,upper,contains,he]
  · simp only [endpointSum,endpointProfile,ite_eq_right he,mul_zero,Finset.sum_const_zero]

end StarMoments
