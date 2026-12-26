module
public import BNNICertificates.Exchange
@[expose] public noncomputable section
namespace BNNICertificates
open scoped Classical
open Finset

variable {C a b s t : Side} {F G H : Topology} {i j n : ℕ}

theorem Swap.balance (w : Swap F G s t) (h : neighbor n F G) :
    ∑ i ∈ s, ∑ j ∈ «universe» n \ s, signAt t i * change F G i j = 0 := by
  have sub := (h.1.2.2.1 _ w.removed.1).1
  have total : (∑ i ∈ s, ∑ j ∈ «universe» n, signAt t i * change F G i j) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [← mul_sum,h.row (sub hi),mul_zero]
  have z : (∑ i ∈ s, ∑ j ∈ s, signAt t i * change F G i j) =
      -(∑ i ∈ s, ∑ j ∈ s, signAt t i * change F G i j) := by
    conv_rhs => rw [sum_comm]
    simp only [← sum_neg_distrib]
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    rw [change_symm F G j i,w.changes]
    by_cases u : i ∈ t <;> by_cases v : j ∈ t <;>
      simp [signAt,hi,hj,u,v]
  have eq : (∑ i ∈ s, ∑ j ∈ «universe» n \ s, signAt t i * change F G i j) +
      (∑ i ∈ s, ∑ j ∈ s, signAt t i * change F G i j) = 0 := by
    rw [← sum_add_distrib]
    exact (sum_congr rfl fun _ _ => sum_sdiff sub).trans total
  linarith

theorem Swap.unit (w : Swap F G s t) (h : neighbor n F G) : -2 * gain n F G (cut s) ≤ 1 := by
  have hs := w.removed.1
  have sub := (h.1.2.2.1 _ hs).1
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < s.card by
    have := (h.1.2.2.1 _ hs).2.2.1; omega)
  let X := «universe» n \ s
  let f := mass (below F s)
  let g := mass (below (reroot n r F) X)
  let a := fun i => f i * signAt t i
  let b := fun i => g i * signAt t i
  have u : ∑ i ∈ s, f i = 1 := h.1.normal_side hs
  have v : ∑ i ∈ X, g i = 1 := h.1.opposite hs hr
  have point (i) (hi : i ∈ s) (j) (hj : j ∈ X) :
      -2 * change F G i j = f i * g j + a i * b j := by
    rw [w.signed hi (mem_sdiff.mp hj).2,factor h.1 hs hr hi hj]
    unfold a b f g X
    ring
  have signed (i) (hi : i ∈ s) (j) (hj : j ∈ X) :
      -2 * (signAt t i * change F G i j) = a i * g j + f i * b j := by
    rw [mul_left_comm,point i hi j hj]
    unfold a b
    by_cases k : i ∈ t <;> simp only [signAt,k,ite_true,ite_false] <;> ring
  have eq : -2 * gain n F G (cut s) =
      (∑ i ∈ s, f i) * (∑ j ∈ X, g j) + (∑ i ∈ s, a i) * (∑ j ∈ X, b j) := by
    rw [gain_cut F G sub,mul_sum,sum_mul,sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl (point _ hi)
  have eq' : -2 * (∑ i ∈ s, ∑ j ∈ X, signAt t i * change F G i j) =
      (∑ i ∈ s, a i) * (∑ j ∈ X, g j) + (∑ i ∈ s, f i) * (∑ j ∈ X, b j) := by
    rw [mul_sum,sum_mul,sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl (signed _ hi)
  rw [w.balance h,u,v,mul_zero,mul_one,one_mul] at eq'
  rw [eq,u,v,show (∑ i ∈ s, a i) = -(∑ j ∈ X, b j) by linarith]
  nlinarith [sq_nonneg (∑ j ∈ X, b j)]

theorem Swap.norm (w : Swap F G s t) (h : neighbor n F G) :
    (∑ i ∈ «universe» n, ∑ j ∈ («universe» n).filter (i < ·), |change F G i j|) =
    -2 * gain n F G (cut s) := by
  have z := h.pendants (fun _ => (1:ℝ)/2)
  have z' : gain n F G (fun _ _ => 1) = 0 := by norm_num at z; exact z
  rw [← zero_add (-2 * _),← z']
  simp only [gain_eq,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases e : i ∈ s ↔ j ∈ s
  · simp [cut,e,abs_of_nonneg (w.same e)]
  simp only [cut,ite_eq_right e,abs_of_nonpos (w.cross e)]
  ring

end BNNICertificates
