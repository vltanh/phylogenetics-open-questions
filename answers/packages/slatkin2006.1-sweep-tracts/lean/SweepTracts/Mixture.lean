module

public import SweepTracts.SelectionDefs
public import SweepTracts.Rows

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts

variable {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]
variable (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1)
variable (hn : ∀ i a, 0 ≤ w i a)

omit [Fintype I] in
include hw in
theorem pin_mass (U : Finset I) (x : I → A) (i : I) :
    ∑ a, pin w U x i a = 1 := by
  by_cases hi : i ∈ U <;> simp [pin,hi,hw]

omit [Fintype I] [Fintype A] in
include hn in
theorem pin_nonneg (U : Finset I) (x : I → A) (i : I) (a : A) :
    0 ≤ pin w U x i a := by
  unfold pin
  split
  · split <;> norm_num
  · exact hn _ _

theorem blend_identity (ν : I → A → ℝ) (hν : ∀ i, ∑ a, ν i a = 1)
    (d : ℝ) (f : (I → A) → ℝ) :
    mean (productLaw ν) (future w f d) =
      mean (productLaw (blend w ν (Real.exp (-d)))) f := by
  have h (y : I → A) :
      ∑ x, productLaw ν x * reset w d x y = productLaw (blend w ν (Real.exp (-d))) y := by
    let g (i : I) (a : A) := ν i a * (if a = y i then Real.exp (-d) else 0) +
      ν i a * ((1-Real.exp (-d)) * w i (y i))
    have he (i) : ∑ a, g i a = blend w ν (Real.exp (-d)) i (y i) := by
      simp [g, Finset.sum_add_distrib, ← Finset.sum_mul, mul_ite, hν, blend,mul_comm]
    simp only [productLaw,reset,← Finset.prod_mul_distrib]
    simp_rw [← he]
    rw [Fintype.prod_sum g]
    exact Finset.sum_congr rfl fun _ _ => Finset.prod_congr rfl fun _ _ =>
      by simp only [resetProb,g,mul_add]
  unfold mean future
  simp_rw [Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul,h]

include hw in
omit [Fintype I] in
theorem crossing_mass (s : List (A → I)) (x : I → A) (t : ℝ) (i : I) :
    ∑ a, crossing w s x t i a = 1 := by
  simp [crossing, blend, Finset.sum_add_distrib, ← Finset.mul_sum, hw, pin_mass w hw]

include hn in
omit [Fintype I] in
theorem crossing_nonneg (s : List (A → I)) (x : I → A) (t : ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (i : I) (a : A) :
    0 ≤ crossing w s x t i a := by
  exact add_nonneg (mul_nonneg ht (pin_nonneg w hn _ _ _ _))
    (mul_nonneg (sub_nonneg.mpr ht') (hn _ _))

omit [Fintype I] in
theorem crossing_neutral (s : List (A → I)) (x : I → A) (t : ℝ)
    (i : I) (hi : i ∉ spaces s) : crossing w s x t i = w i := by
  ext a
  simp [crossing,blend,pin,hi]
  ring

variable (s : List (A → I)) (μ : (I → A) → ℝ) (hμ : founding s μ)

include hw hμ in
theorem sweep_mass : ∑ x, sweepLaw w s μ x = 1 := by
  unfold sweepLaw
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum, product_mass _ (pin_mass w hw _ _),hμ.2.1]

include hn hμ in
theorem sweep_nonneg (y : I → A) : 0 ≤ sweepLaw w s μ y := by
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hμ.1 x)
    (Finset.prod_nonneg fun i _ => pin_nonneg w hn _ _ _ _)

include hμ in
theorem sweep_founder (y : I → A) (hy : sweepLaw w s μ y ≠ 0) :
    ∃ f, carriers y s Set.univ f := by
  obtain ⟨x,_,h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp h
  obtain ⟨f,hf⟩ := hμ.2.2 x h₁
  have he (j) (hj : j ∈ s) (a) : y (j a) = x (j a) := by
    by_contra hne
    apply h₂
    refine Finset.prod_eq_zero (Finset.mem_univ (j a)) ?_
    simp [pin, spaces_mem s j hj a, Ne.symm hne]
  have haux : ∀ r : List (A → I), ∀ S, (∀ j ∈ r, ∀ a, y (j a) = x (j a)) →
      carriers x r S f → carriers y r S f := by
    intro r S hh
    induction r generalizing S with
    | nil => exact id
    | cons j r ih =>
      rintro ⟨T,h₃,h₄⟩
      refine ⟨T,?_,ih _ (fun k hk => hh k (List.mem_cons_of_mem _ hk)) h₄⟩
      intro a ha
      rw [hh j List.mem_cons_self]
      exact h₃ _ ha
  exact ⟨f,haux s _ he hf⟩

include hw in
/-- `prop:marker` Marker distribution under a mixture of focal maps. -/
theorem sweep_profile (d : ℝ) (f : (I → A) → ℝ) :
    mean (sweepLaw w s μ) (future w f d) = mean μ (fun x =>
      mean (productLaw (crossing w s x (Real.exp (-d)))) f) := by
  have h (x) := blend_identity w (pin w (spaces s) x) (pin_mass w hw _ _) d f
  unfold crossing
  simp_rw [← h]
  simp only [mean,sweepLaw,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

end SweepTracts
