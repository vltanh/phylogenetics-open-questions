module

public import SampledNetwork.Records

set_option autoImplicit false

@[expose] public section

namespace SampledNetwork
open Relation Finset
open scoped Classical BigOperators

noncomputable section

variable {m b : ℕ} {γ : ℝ} {Ω : Type} [Fintype Ω] {w : Fin m → Ω → ℝ}

lemma thinning (e : Fin m → Ω → Prop) (positive : 0 < γ)
    (nonneg : ∀ i x, 0 ≤ w i x) (total : ∀ i, (∑ x, w i x) = 1)
    (mass : ∀ i, γ ≤ eventMass (w i) (e i)) :
    ∃ f : Fin m → Ω → Bool → ℝ,
      (∀ i x t, 0 ≤ f i x t) ∧ (∀ i x, ∑ t, f i x t = w i x) ∧
      (∀ i t, ∑ x, f i x t = if t then γ else 1-γ) ∧ (∀ i x, ¬e i x → f i x true = 0) := by
  let p := fun i => eventMass (w i) (e i)
  let z := fun i x => if e i x then γ / p i * w i x else 0
  have pp (i) : 0 < p i := positive.trans_le (mass i)
  have sum (i) : ∑ x, z i x = γ := by
    unfold z
    rw [← sum_filter,← mul_sum]
    exact div_mul_cancel₀ γ (pp i).ne'
  refine ⟨fun i x t => if t then z i x else w i x - z i x,?_,?_,?_,?_⟩
  · intro i x t
    have h := nonneg i x
    cases t
    · simp only [Bool.false_eq_true,ite_false,sub_nonneg,z]
      split
      · exact mul_le_of_le_one_left h ((div_le_one (pp i)).mpr (mass i))
      exact h
    simp only [ite_true,z]
    split
    · exact mul_nonneg (div_nonneg positive.le (pp i).le) h
    exact le_rfl
  · intro i x
    simp
  · intro i t
    cases t <;> simp [sum_sub_distrib,sum,total]
  · intro i x hx
    simp [z,hx]

lemma trial_tail (e : Fin m → Ω → Prop) (positive : 0 < γ)
    (nonneg : ∀ i x, 0 ≤ w i x) (total : ∀ i, (∑ x, w i x) = 1)
    (mass : ∀ i, γ ≤ eventMass (w i) (e i)) :
    productMass w (fun a => hits e a ≤ 2*b) ≤ sparseTail m γ b := by
  obtain ⟨f,nn,marg,trial,off⟩ := thinning e positive nonneg total mass
  let A := @Finset.filter _ (fun a => hits e a ≤ 2*b) (fun _ => Classical.propDecidable _) univ
  let B := @Finset.filter _ (fun t : Fin m → Bool =>
    (univ.filter (fun i => t i = true)).card ≤ 2*b) (fun _ => Classical.propDecidable _) univ
  let F := fun (a : Fin m → Ω) (t : Fin m → Bool) => ∏ i, f i (a i) (t i)
  have row (a) : ∏ i, w i (a i) = ∑ t, F a t := by
    simp_rw [← marg]
    exact Fintype.prod_sum _
  have col (t : Fin m → Bool) : ∏ i, (if t i then γ else 1-γ) = ∑ a, F a t := by
    refine Eq.trans ?_ (Fintype.prod_sum (fun i x => f i x (t i)))
    exact prod_congr rfl fun i _ => (trial i (t i)).symm
  have sub (a) (ha : a ∈ A) : ∑ t, F a t = ∑ t ∈ B, F a t := by
    symm
    apply sum_subset (subset_univ _)
    intro t _ ht
    by_contra nz
    apply ht
    simp only [B,A,mem_filter,mem_univ,true_and] at ha ⊢
    refine le_trans (card_le_card ?_) ha
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    by_contra nh
    apply nz
    exact prod_eq_zero (mem_univ i) (by rw [(mem_filter.mp hi).2,off i (a i) nh])
  change ∑ a ∈ A, (∏ i, w i (a i)) ≤ ∑ t ∈ B, ∏ i, if t i then γ else 1-γ
  simp_rw [row,col]
  rw [sum_congr (rfl : A = A) sub,sum_comm]
  exact sum_le_sum fun t _ => sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => prod_nonneg fun i _ => nn i _ _)

end

end SampledNetwork
