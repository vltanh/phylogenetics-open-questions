module

public import DistanceMoments.Defs

set_option autoImplicit false

@[expose] public section

namespace DistanceMoments
noncomputable section
open Finset

variable {X H : Type} [Fintype H] {p : H → ℝ} {s : Switch H} {i j h : H}
    {Z : Switch H → Metric X} {u : H → Metric X} {Q : Quartet X}
open scoped Classical

lemma Interior.weight_pos (hp : Interior p) (s : Switch H) : 0 < weight p s :=
  prod_pos fun i _ => by
    split
    · exact (hp i).1
    exact sub_pos.mpr (hp i).2

lemma expect_add (p : H → ℝ) (a b : Switch H → ℝ) :
    expect p (fun s => a s + b s) = expect p a + expect p b := by
  simp only [expect,mul_add,sum_add_distrib]

lemma expect_sub (p : H → ℝ) (a b : Switch H → ℝ) :
    expect p (fun s => a s - b s) = expect p a - expect p b := by
  simp only [expect,mul_sub,sum_sub_distrib]

lemma expect_smul (p : H → ℝ) (c : ℝ) (a : Switch H → ℝ) :
    expect p (fun s => c * a s) = c * expect p a := by
  simp only [expect,mul_sum,mul_left_comm c]

lemma expect_sum {A : Type} [Fintype A] (p : H → ℝ) (f : A → Switch H → ℝ) :
    expect p (fun s => ∑ i, f i s) = ∑ i, expect p (f i) := by
  simp only [expect,mul_sum]
  rw [sum_comm]

lemma expect_product (p : H → ℝ) (f : H → Bool → ℝ) :
    expect p (fun s => ∏ i, f i (s i)) =
      ∏ i, (p i * f i true + (1-p i) * f i false) := by
  let g (i : H) (b : Bool) := (if b then p i else 1 - p i) * f i b
  have t := Fintype.prod_sum (κ := fun _ => Bool) g
  simp only [Fintype.sum_bool,g,prod_mul_distrib] at t
  simpa [expect,weight] using t.symm

lemma weight_sum (p : H → ℝ) : ∑ s, weight p s = 1 := by
  simpa [expect] using expect_product p (fun _ _ => 1)

lemma expect_const (p : H → ℝ) (c : ℝ) : expect p (fun _ => c) = c := by
  rw [expect,← sum_mul,weight_sum,one_mul]

def bit (b : Bool) : ℝ := if b then 1 else 0

def noise (p : H → ℝ) (i : H) (s : Switch H) := bit (s i) - p i

lemma noise_mean (p : H → ℝ) (i : H) : expect p (noise p i) = 0 := by
  let f (j : H) (b : Bool) := if j = i then bit b - p j else 1
  have q : noise p i = fun s => ∏ j, f j (s j) := by
    funext s
    exact (Fintype.prod_ite_eq' i (fun j => bit (s j) - p j)).symm
  rw [q,expect_product]
  refine prod_eq_zero (mem_univ i) ?_
  simp [f,bit]
  ring

lemma noise_cross (p : H → ℝ) (m : i ≠ j) :
    expect p (fun s => noise p i s * noise p j s) = 0 := by
  let f (k : H) (b : Bool) := (if k = i then bit b - p k else 1) *
    (if k = j then bit b - p k else 1)
  have q : (fun s => noise p i s * noise p j s) = fun s => ∏ k, f k (s k) := by
    funext s
    simp only [f,prod_mul_distrib,Fintype.prod_ite_eq',noise]
  rw [q,expect_product]
  refine prod_eq_zero (mem_univ i) ?_
  simp [f,bit,m]
  ring

def variance (x : ℝ) := x * (1-x)

omit [Fintype H] in
lemma Interior.var_pos (hp : Interior p) (i : H) : 0 < variance (p i) :=
  mul_pos (hp i).1 (sub_pos.mpr (hp i).2)

omit [Fintype H] in
lemma noise_sq (p : H → ℝ) (i : H) (s : Switch H) :
    (noise p i s)^2 = (1-2*p i) * noise p i s + variance (p i) := by
  unfold noise variance bit
  split <;> ring

lemma noise_var (p : H → ℝ) (i : H) :
    expect p (fun s => noise p i s * noise p i s) = variance (p i) := by
  simp only [← sq,noise_sq,expect_add,expect_smul,expect_const,noise_mean,mul_zero,zero_add]

lemma Affine.centered (a : Affine Z u) (p : H → ℝ) (s : Switch H) (x : X × X) :
    Z s x - mean p Z x = ∑ h, noise p h s * u h x := by
  let c := Z (fun _ => false) x + ∑ h, p h * u h x
  have v (w : Switch H) : Z w x = c + ∑ h, u h x * noise p h w := by
    rw [a w x,show c = _ by rfl,add_assoc,← sum_add_distrib]
    refine congrArg (_ + ·) (sum_congr rfl (fun h _ => ?_))
    simp only [noise,bit]
    split <;> ring
  have m : mean p Z x = c := by
    simp only [mean,v,expect_add,expect_const,expect_sum,expect_smul,noise_mean,mul_zero,
      sum_const_zero,add_zero]
  rw [m,v s,add_sub_cancel_left]
  exact sum_congr rfl (fun _ _ => mul_comm _ _)

def contrast (p : H → ℝ) (Z : Switch H → Metric X) (Q : Quartet X) (s : Switch H) :=
  Q.eval (Z s - mean p Z)

lemma Affine.contrast (a : Affine Z u) (p : H → ℝ) (Q : Quartet X) (s : Switch H) :
    contrast p Z Q s = ∑ i, Q.eval (u i) * noise p i s := by
  simp only [DistanceMoments.contrast,Quartet.eval,Pi.sub_apply,a.centered,
    ← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl (fun i _ => by ring)

lemma Affine.contrast_mean (a : Affine Z u) (p : H → ℝ) (Q : Quartet X) :
    DistanceMoments.expect p (DistanceMoments.contrast p Z Q) = 0 := by
  simp only [funext (a.contrast p Q),expect_sum,expect_smul,noise_mean,mul_zero,sum_const_zero]

lemma Affine.unique (a : Affine Z u) (q : Isolates Q u i) (p : H → ℝ) (s : Switch H) :
    DistanceMoments.contrast p Z Q s = Q.eval (u i) * noise p i s := by
  rw [a.contrast,sum_eq_single_of_mem i (mem_univ _)]
  exact fun j _ v => by rw [q.2 _ v,zero_mul]

end
end DistanceMoments
