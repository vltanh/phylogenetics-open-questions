module

public import SweepTracts.TreeDefs
public import SweepTracts.Local

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts

variable {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]
variable (w : I → A → ℝ) (d : ℝ)

theorem joint_add (f g : (I → A) → (I → A) → ℝ) :
    jointMean w d (fun x y => f x y + g x y) = jointMean w d f + jointMean w d g := by
  simp only [joint_expand, mul_add, Finset.sum_add_distrib]

theorem joint_scale (c : ℝ) (f : (I → A) → (I → A) → ℝ) :
    jointMean w d (fun x y => c * f x y) = c * jointMean w d f := by
  simp only [joint_expand, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem joint_first (hw : ∀ i, ∑ a, w i a = 1) (f : (I → A) → ℝ) :
    jointMean w d (fun x _ => f x) = mean (productLaw w) f := by
  simp only [jointMean, future, ← Finset.sum_mul, reset_mass w hw, one_mul]

theorem joint_second (hw : ∀ i, ∑ a, w i a = 1)
    (hn : ∀ i a, 0 ≤ w i a) (hd : 0 ≤ d) (f : (I → A) → ℝ) :
    jointMean w d (fun _ y => f y) = mean (productLaw w) f := by
  rw [← joint_first w d hw f, joint_expand, joint_expand, Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by
    rw [(reset_reversible w hn d hd).2.2]

theorem joint_const (hw : ∀ i, ∑ a, w i a = 1) (c : ℝ) :
    jointMean w d (fun _ _ => c) = c := by
  rw [joint_first w d hw]
  simp only [mean, ← Finset.sum_mul, product_mass w hw, one_mul]

private theorem replica {X : Type*} [Fintype X] (μ : X → ℝ) (f : X → ℝ) (h : ∑ x, μ x = 1)
    (g : X → X → X) (hg : ∀ x y, g (g x y) (g y x) = x)
    (hp : ∀ x y, μ x * μ y = μ (g x y) * μ (g y x)) :
    mean μ f = mean μ (fun x => mean μ (fun y => f (g x y))) := by
  let σ (p : X × X) := (g p.1 p.2,g p.2 p.1)
  have hi : Function.Involutive σ := fun p => by simp [σ, hg]
  have he := Fintype.sum_bijective σ hi.bijective
    (fun p => μ p.1 * μ p.2 * f (g p.1 p.2))
    (fun p => μ p.1 * μ p.2 * f p.1)
    (fun p => by dsimp [σ]; rw [← hp])
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at he
  simp only [mean,Finset.mul_sum, ← mul_assoc]
  rw [he]
  simp only [← Finset.sum_mul, ← Finset.mul_sum, h, mul_one]

/-- `lem:product` Independent exposure of disjoint sets of rows at both markers. -/
theorem joint_splice (hw : ∀ i, ∑ a, w i a = 1)
    (T : Finset I) (f : (I → A) → (I → A) → ℝ) :
    jointMean w d f = jointMean w d (fun x y =>
      jointMean w d (fun u v => f (splice T x u) (splice T y v))) := by
  let μ (p : (I → A) × (I → A)) := productLaw w p.1 * reset w d p.1 p.2
  have h (f : (I → A) → (I → A) → ℝ) :
      jointMean w d f = mean μ (fun p => f p.1 p.2) := by
    rw [joint_expand, mean, Fintype.sum_prod_type]
  have hm : ∑ p, μ p = 1 := by
    have he := joint_const w d hw 1
    rw [h] at he
    simpa [mean] using he
  let g (p q : (I → A) × (I → A)) :=
    (splice T p.1 q.1, splice T p.2 q.2)
  have hg (p q) : g (g p q) (g q p) = p := by
    ext i <;> simp [g,splice] <;> split <;> simp_all
  have hp (p q) : μ p * μ q = μ (g p q) * μ (g q p) := by
    unfold μ productLaw reset
    simp only [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ T <;> simp [g, splice, resetProb, hi, mul_comm]
  simp_rw [h]
  exact replica μ _ hm g hg hp

theorem mean_splice (hw : ∀ i, ∑ a, w i a = 1)
    (T : Finset I) (f : (I → A) → ℝ) :
    mean (productLaw w) f = mean (productLaw w) (fun x =>
      mean (productLaw w) (fun u => f (splice T x u))) := by
  have h := joint_splice w 0 hw T (fun x _ => f x)
  simpa only [joint_first w 0 hw] using h

theorem joint_residual (hw : ∀ i, ∑ a, w i a = 1) (hn : ∀ i a, 0 ≤ w i a) (hd : 0 ≤ d)
    (f g : (I → A) → ℝ) (a b : ℝ)
    (hf : mean (productLaw w) f = a) (hg : mean (productLaw w) g = b) :
    both w d f g = a*b + both w d (fun x => f x - a) (fun y => g y - b) := by
  have h : (fun x y => f x * g y) = fun x y =>
      ((f x * b + a * g y) + -(a*b)) + (f x - a) * (g y - b) := by
    ext x y
    ring
  unfold both
  rw [h, joint_add, joint_add, joint_add, joint_const w d hw, joint_first w d hw,
    joint_second w d hw hn hd]
  have hx : mean (productLaw w) (fun x => f x * b) = a*b := by
    rw [← hf]
    simp [mean, Finset.sum_mul, mul_assoc]
  have hy : mean (productLaw w) (fun y => a * g y) = a*b := by
    rw [← hg]
    simp [mean, Finset.mul_sum, mul_left_comm]
  rw [hx,hy]
  ring

theorem both_decompose (hw : ∀ i, ∑ a, w i a = 1)
    (hn : ∀ i a, 0 ≤ w i a) (hd : 0 ≤ d) (S : Finset I)
    (f g u v : (I → A) → ℝ)
    (hf : ∀ x, mean (productLaw w) (fun z => f (splice S x z)) = u x)
    (hg : ∀ y, mean (productLaw w) (fun z => g (splice S y z)) = v y) :
    both w d f g = both w d u v + jointMean w d (fun x y =>
      both w d (fun z => f (splice S x z) - u x) (fun z => g (splice S y z) - v y)) := by
  unfold both
  rw [joint_splice w d hw S, ← joint_add]
  exact congrArg (jointMean w d) (funext fun x => funext fun y =>
    joint_residual w d hw hn hd _ _ _ _ (hf x) (hg y))

theorem both_zero_left (g : (I → A) → ℝ) :
    both w d (fun _ => 0) g = 0 := by simp [both, joint_expand]

theorem both_zero_right (f : (I → A) → ℝ) :
    both w d f (fun _ => 0) = 0 := by simp [both, joint_expand]

theorem both_scale (a b : ℝ) (f g : (I → A) → ℝ) :
    both w d (fun x => a * f x) (fun y => b * g y) = a*b*both w d f g := by
  unfold both
  rw [← joint_scale]
  exact congrArg (jointMean w d) (funext fun x => funext fun y => by ring)

end SweepTracts
