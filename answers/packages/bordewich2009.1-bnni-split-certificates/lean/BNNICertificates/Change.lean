module
public import BNNICertificates.Factor
@[expose] public noncomputable section
namespace BNNICertificates
open scoped Classical
open Finset

variable {C a b s t : Side} {F G H : Topology} {i j n : ℕ}

def change (F G : Topology) (i j : ℕ) := weight F i j - weight G i j

theorem change_symm (F G : Topology) (i j : ℕ) :
    change F G i j = change F G j i := by
  unfold change weight
  simp only [show ∀ s : Side, (i ∈ s ↔ j ∈ s) = (j ∈ s ↔ i ∈ s) from
    fun _ => propext Iff.comm]

theorem gain_eq (n : ℕ) (F G : Topology) (D : Matrix) :
    gain n F G D = ∑ i ∈ «universe» n, ∑ j ∈ («universe» n).filter (i < ·),
      change F G i j * D i j := by
  simp only [gain,score,change,sub_mul,sum_sub_distrib]

theorem change_zero (F G : Topology) (i : ℕ) : change F G i i = 0 := by
  simp [change,weight]

theorem neighbor.row (h : neighbor n F G) (hi : i ∈ «universe» n) :
    ∑ j ∈ «universe» n, change F G i j = 0 := by
  rw [← add_sum_erase _ _ hi,change_zero,zero_add]
  simp only [change,sum_sub_distrib,h.1.row_sum hi,h.2.1.row_sum hi,sub_self]

theorem double_gain (n : ℕ) (F G : Topology) (D : Matrix) (sym : ∀ i j, D i j = D j i) :
    2 * gain n F G D = ∑ i ∈ «universe» n, ∑ j ∈ «universe» n, change F G i j * D i j := by
  let R := fun i j => if i < j then change F G i j * D i j else 0
  have eq (i j) : change F G i j * D i j = R i j + R j i := by
    rcases lt_trichotomy i j with lt|e|gt
    · simp [R,lt,lt.not_gt]
    · subst j
      simp [R,change_zero]
    simp only [R,gt,gt.not_gt,ite_true,ite_false,zero_add,change_symm F G i j,sym i j]
  have g : gain n F G D = ∑ i ∈ «universe» n, ∑ j ∈ «universe» n, R i j := by
    simp only [gain_eq,sum_filter,R]
  rw [g,two_mul]
  conv_rhs =>
    arg 2
    ext i
    arg 2
    ext j
    rw [eq i j]
  simp only [sum_add_distrib]
  congr 1
  exact sum_comm

theorem neighbor.pendants (h : neighbor n F G) (p : ℕ → ℝ) :
    gain n F G (fun i j => p i + p j) = 0 := by
  have z : (∑ i ∈ «universe» n, ∑ j ∈ «universe» n, change F G i j * p i) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    rw [← sum_mul,h.row hi,zero_mul]
  have eq := double_gain n F G (fun i j => p i + p j) (fun _ _ => add_comm _ _)
  simp only [mul_add,sum_add_distrib,z,zero_add] at eq
  rw [sum_comm] at eq
  have swap : (∑ j ∈ «universe» n, ∑ i ∈ «universe» n, change F G i j * p j) = 0 := by
    apply Eq.trans _ z
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    rw [change_symm]
  linarith

theorem neighbor.additive (h : neighbor n F G) (H : Topology) (ℓ : Side → ℝ) (p : ℕ → ℝ) :
    gain n F G (trueDistance H ℓ p) = ∑ s ∈ H, ℓ s * gain n F G (cut s) := by
  have eq := congrArg (fun z => z + gain n F G (trueDistance H ℓ (fun _ => 0))) (h.pendants p)
  simp only [zero_add] at eq
  rw [← exact_gain,← eq]
  simp only [gain_eq,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
  rw [← mul_add]
  simp [trueDistance,(mem_filter.mp hj).2.ne]

theorem gain_cut (F G : Topology) (hs : s ⊆ «universe» n) :
    gain n F G (cut s) = ∑ i ∈ s, ∑ j ∈ «universe» n \ s, change F G i j := by
  have eq := double_gain n F G (cut s) (by
    intro i j
    simp only [cut,show (i ∈ s ↔ j ∈ s) = (j ∈ s ↔ i ∈ s) from propext Iff.comm])
  let X := «universe» n \ s
  have inside (i) (hi : i ∈ s) :
      (∑ j ∈ «universe» n, change F G i j * cut s i j) = ∑ j ∈ X, change F G i j := by
    rw [← sum_sdiff hs]
    have h0 : (∑ j ∈ s, change F G i j * cut s i j) = 0 := by
      exact sum_eq_zero fun j hj => by simp [cut,hi,hj]
    rw [h0,add_zero]
    exact sum_congr rfl fun j hj => by simp [cut,hi,(mem_sdiff.mp hj).2]
  have outside (i) (hi : i ∈ X) :
      (∑ j ∈ «universe» n, change F G i j * cut s i j) = ∑ j ∈ s, change F G j i := by
    rw [← sum_sdiff hs]
    have h0 : (∑ j ∈ X, change F G i j * cut s i j) = 0 :=
      sum_eq_zero fun j hj => by simp [cut,(mem_sdiff.mp hi).2,(mem_sdiff.mp hj).2]
    rw [h0,zero_add]
    exact sum_congr rfl fun j hj => by simp [cut,(mem_sdiff.mp hi).2,hj,change_symm F G i j]
  rw [← sum_sdiff hs,sum_congr rfl inside,sum_congr rfl outside,sum_comm (s := X)] at eq
  unfold X at eq
  linarith

end BNNICertificates
