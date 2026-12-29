module

public import JointAncestry.Defs

@[expose] public section
noncomputable section
open scoped Classical
namespace JointAncestry

theorem avg_const {X : Type*} [Fintype X] (p : Law X) (a : ℝ) :
    avg p (fun _ => a) = a := by simp [avg,← Finset.sum_mul,p.total]

theorem avg_mono {X : Type*} [Fintype X] (p : Law X) {f g : X → ℝ}
    (h : ∀ x, 0 < p.prob x → f x ≤ g x) : avg p f ≤ avg p g := by
  apply Finset.sum_le_sum
  intro x _
  rcases (p.positive x).eq_or_lt with e|e
  · rw [← e,zero_mul,zero_mul]
  · exact mul_le_mul_of_nonneg_left (h x e) e.le

theorem avg_eq {X : Type*} [Fintype X] (p : Law X) {f g : X → ℝ}
    (h : ∀ x, 0 < p.prob x → f x = g x) : avg p f = avg p g :=
  le_antisymm (avg_mono p fun x hx => (h x hx).le) (avg_mono p fun x hx => (h x hx).ge)

theorem avg_scale {X : Type*} [Fintype X] (p : Law X) (a : ℝ) (f : X → ℝ) :
    avg p (fun x => a * f x) = a * avg p f := by
  unfold avg
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem avg_affine {X : Type*} [Fintype X] (p : Law X) (a b : ℝ) (f : X → ℝ) :
    avg p (fun x => a * f x + b) = a * avg p f + b := by
  simp only [avg,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,p.total,one_mul]
  rw [Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem avg_swap {X Y : Type*} [Fintype X] [Fintype Y] (p : Law X) (r : Law Y)
    (f : X → Y → ℝ) :
    avg p (fun x => avg r (f x)) = avg r (fun y => avg p (fun x => f x y)) := by
  simp only [avg,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem avg_bind {X Y : Type*} [Fintype X] [Fintype Y] (p : Law X)
    (K : X → Law Y) (f : Y → ℝ) :
    avg (bind p K) f = avg p (fun x => avg (K x) f) := by
  simp only [avg,bind,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  exact Finset.sum_comm

theorem avg_push {X Y : Type*} [Fintype X] [Fintype Y] (p : Law X)
    (g : X → Y) (f : Y → ℝ) :
    avg (push p g) f = avg p (fun x => f (g x)) := by
  rw [push,avg_bind]
  simp [avg,atom,ite_mul]

theorem observed_law {S Y : Type*} [Fintype S] [Fintype Y]
    (p : Law (Genome S)) (m : Law (S → Bool)) (t : List (Law (Routing S)))
    (readout : Genome S → Y) (y : Y) :
    (push (census p m t) readout).prob y =
      ∑ g, if readout g = y then (census p m t).prob g else 0 := by
  simp [push,bind,atom,avg,mul_ite]


end JointAncestry
end
