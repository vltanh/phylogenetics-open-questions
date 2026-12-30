module

public import Bicomb.AllocationFixed

@[expose] public noncomputable section

namespace Bicomb

open scoped Classical

theorem fair_mass (x : Labels) (q : Hierarchy → Prop) :
    mass fairAllocation x q = (∑ a ∈ x.powerset, mass (allocatedLaw a) x q) / 2 ^ x.card := by
  unfold mass fairAllocation
  rw [Finset.sum_comm (s := x.powerset), Finset.sum_div]
  apply Finset.sum_congr rfl
  intro h _
  by_cases he : q h <;> simp [he]

theorem fair_probability : ProbabilityLaw fairAllocation := by
  intro x hx
  refine ⟨fun h => ?_, fun h hb => ?_, ?_⟩
  · exact div_nonneg (Finset.sum_nonneg fun a _ => (allocated_probability a x hx).1 h)
      (by positivity)
  · unfold fairAllocation
    rw [Finset.sum_eq_zero (fun a _ => (allocated_probability a x hx).2.1 h hb), zero_div]
  · rw [fair_mass, Finset.sum_eq_card_nsmul (fun a _ => (allocated_probability a x hx).2.2),
      Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_one, div_self (by positivity)]

theorem fair_support : BicombSupport fairAllocation := by
  intro x hx h hn
  by_contra he
  apply hn
  unfold fairAllocation
  rw [Finset.sum_eq_zero, zero_div]
  intro a _
  by_contra ha
  exact he (allocated_support a x hx h ha)

theorem fair_exchangeable : Exchangeable fairAllocation := by
  intro x _ h σ
  rw [fairAllocation, fairAllocation, Finset.card_image_of_injective _ σ.injective,
    Finset.powerset_image, Finset.sum_image (Finset.image_injective σ.injective).injOn]
  simp only [allocated_relabel]

private theorem fair_average {s x : Labels} (hsx : s ⊆ x) (f : Labels → ℝ)
    (he : ∀ a b : Labels, (∀ i ∈ s, i ∈ a ↔ i ∈ b) → f a = f b) :
    (∑ a ∈ x.powerset, f a) / 2 ^ x.card = (∑ a ∈ s.powerset, f a) / 2 ^ s.card := by
  have aux (u : Labels) (hd : Disjoint s u) :
      (∑ a ∈ (s ∪ u).powerset, f a) / 2 ^ (s ∪ u).card =
        (∑ a ∈ s.powerset, f a) / 2 ^ s.card := by
    induction u using Finset.induction_on with
    | empty => simp
    | @insert i u hi ih =>
      have his : i ∉ s := fun h => Finset.disjoint_left.mp hd h (Finset.mem_insert_self _ _)
      have hiu : i ∉ s ∪ u := by simp [his, hi]
      have hdu : Disjoint s u := Finset.disjoint_of_subset_right (Finset.subset_insert _ _) hd
      have hf : ∀ a, f (insert i a) = f a := by
        intro a
        apply he
        intro j hj
        have hne : j ≠ i := by rintro rfl; contradiction
        simp [hne]
      rw [show s ∪ insert i u = insert i (s ∪ u) by ext; simp,
        Finset.sum_powerset_insert hiu, Finset.card_insert_of_notMem hiu, pow_succ]
      simp only [hf]
      rw [← ih hdu, ← two_mul, mul_comm (2 : ℝ), mul_div_mul_right _ _ (by norm_num)]
  simpa only [Finset.union_sdiff_of_subset hsx] using aux (x \ s) Finset.disjoint_sdiff

theorem fair_sampling : SamplingConsistent fairAllocation := by
  intro x s hs hsx t
  rw [fair_mass, fairAllocation]
  simp_rw [allocated_sampling _ x s hs hsx t]
  exact fair_average hsx (fun a => allocatedLaw a s t) (fun _ _ he => allocated_congr he t)

end Bicomb
