module
public import BNNICertificates.Linear
@[expose] public noncomputable section
namespace BNNICertificates
open scoped Classical
open Finset

namespace Elim
variable {I J : Type}

theorem eliminate (A : I → J → ℤ) (b : I → ℝ) (U : Finset J)
    (R : Finset (List I)) (P : List I → Prop)
    (valid : ∀ l ∈ R, P l)
    (add : ∀ l k u v, P l → P k → P (combine l k u v))
    (none : ∀ l, P l → (∀ j ∈ U, 0 ≤ coeff A l j) → (l.map b).sum ≤ 0) :
    ∃ x : J → ℝ, (∀ j, 0 ≤ x j) ∧ ∀ l ∈ R, total A b U x l ≤ 0 := by
  classical
  induction U using Finset.induction_on generalizing R P with
  | empty =>
    refine ⟨fun _ => 0,fun _ => le_rfl,?_⟩
    intro l hl
    simpa [total] using none l (valid _ hl) (by simp)
  | @insert j U hj ih =>
    let c := fun l => coeff A l j
    let cross := fun z : List I × List I =>
      combine z.1 z.2 (c z.2).toNat (-c z.1).toNat
    let L := R.filter fun l => c l < 0
    let H := R.filter fun l => 0 < c l
    let R' := (R.filter fun l => 0 ≤ c l) ∪ (L ×ˢ H).image cross
    let P' := fun l => P l ∧ 0 ≤ c l
    have good : ∀ l ∈ R', P' l := by
      intro l hl
      rcases mem_union.mp hl with h|h
      · obtain ⟨a,b⟩ := mem_filter.mp h
        exact ⟨valid _ a,b⟩
      obtain ⟨⟨u,v⟩,hm,rfl⟩ := mem_image.mp h
      obtain ⟨x,y⟩ := mem_product.mp hm
      obtain ⟨hu,hn⟩ := mem_filter.mp x
      obtain ⟨hv,hp⟩ := mem_filter.mp y
      refine ⟨add _ _ _ _ (valid _ hu) (valid _ hv),?_⟩
      change 0 ≤ coeff A (combine u v (c v).toNat (-c u).toNat) j
      rw [combine_coeff,Int.toNat_of_nonneg hp.le,Int.toNat_of_nonneg (neg_nonneg.mpr hn.le)]
      unfold c
      exact le_of_eq (by ring)
    have closed : ∀ l k u v, P' l → P' k → P' (combine l k u v) := by
      intro l k u v hl hk
      refine ⟨add _ _ _ _ hl.1 hk.1,?_⟩
      unfold c
      rw [combine_coeff]
      exact add_nonneg (mul_nonneg (by positivity) hl.2) (mul_nonneg (by positivity) hk.2)
    have cert : ∀ l, P' l → (∀ i ∈ U, 0 ≤ coeff A l i) → (l.map b).sum ≤ 0 := by
      intro l hl h
      apply none _ hl.1
      intro i hi
      rcases mem_insert.mp hi with e|m
      · exact e.symm ▸ hl.2
      exact h i m
    obtain ⟨x,hx,test⟩ := ih R' P' good closed cert
    obtain ⟨t,ht,safe⟩ := interval R (fun l => (c l : ℝ)) (total A b U x) (by
      intro l hl h
      exact test _ (mem_union_left _ (mem_filter.mpr ⟨hl,by exact_mod_cast h⟩))) (by
      intro u hu v hv neg pos
      have hn : c u < 0 := by exact_mod_cast neg
      have hp : 0 < c v := by exact_mod_cast pos
      have pl : u ∈ L := mem_filter.mpr ⟨hu,hn⟩
      have ph : v ∈ H := mem_filter.mpr ⟨hv,hp⟩
      have h := test _ (mem_union_right _ (mem_image_of_mem cross
        (show (u,v) ∈ L ×ˢ H from mem_product.mpr ⟨pl,ph⟩)))
      have a : ((c v).toNat : ℝ) = c v := by exact_mod_cast (Int.toNat_of_nonneg hp.le)
      have d : ((-c u).toNat : ℝ) = -(c u : ℝ) := by
        exact_mod_cast (Int.toNat_of_nonneg (neg_nonneg.mpr hn.le))
      change total A b U x (combine u v (c v).toNat (-c u).toNat) ≤ 0 at h
      rwa [combine_total,a,d] at h)
    refine ⟨Function.update x j t,?_,?_⟩
    · intro i
      by_cases e : i = j
      · simpa [e] using ht
      rw [Function.update_of_ne e]
      exact hx i
    intro l hl
    have agree : (∑ i ∈ U, (coeff A l i : ℝ) * Function.update x j t i) =
        ∑ i ∈ U, (coeff A l i : ℝ) * x i := by
      refine sum_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (show i ≠ j from fun e => hj (e ▸ hi))]
    unfold total
    rw [sum_insert hj,agree,Function.update_self,add_comm ((coeff A l j : ℝ) * t),← add_assoc]
    exact safe _ hl

end Elim
end BNNICertificates
