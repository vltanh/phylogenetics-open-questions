module
public import OrderlySplits.Fourier
@[expose] public noncomputable section
namespace OrderlySplits
open scoped Classical
open Finset
variable {h : ℕ} {s t x y : Cube h}

def quad (s : Cube h) (D : Cube h → Cube h → ℝ) :=
  ∑ x, ∑ y, chi s x * chi s y * D x y

def Stationary (D : Cube h → Cube h → ℝ) := ∀ x y a, D (x+a) (y+a) = D x y

theorem quad_cut (n : s ≠ 0) (A : Finset (Cube h)) : quad s (cut A) ≤ 0 := by
  have k (x y : Cube h) :
      chi s x * chi s y * cut A x y =
      (chi s x * chi s y - (chi s x * signAt A x) * (chi s y * signAt A y))/2 := by
    unfold signAt cut
    split_ifs <;> first | ring1 | tauto
  simp only [quad,k,← sum_div,sum_sub_distrib,← mul_sum,← sum_mul,orthogonal,
    ite_eq_right n]
  nlinarith [sq_nonneg (∑ x, chi s x * signAt A x)]

theorem quad_sum {ι : Type*} (I : Finset ι) (f : ι → Cube h → Cube h → ℝ)
    (k : ∀ i, quad s (f i) ≤ 0) : quad s (fun x y => ∑ i ∈ I, f i x y) ≤ 0 := by
  simp only [quad,mul_sum]
  conv_lhs => enter [2,x]; rw [sum_comm]
  rw [sum_comm]
  exact sum_nonpos fun i _ => k i

theorem quad_delta (n : s ≠ 0) (D : Cube h → Cube h → ℝ) : quad s (delta D) ≤ 0 := by
  rw [show delta D = fun x y => ∑ u, ∑ v, cut (strictSide D u v) x y from
    funext fun x => funext fun y => delta_sum D x y]
  exact quad_sum univ (fun u x y => ∑ v, cut (strictSide D u v) x y) fun u =>
    quad_sum univ (fun v => cut (strictSide D u v)) fun _ => quad_cut n _

theorem Stationary.sum {D : Cube h → Cube h → ℝ} (d : Stationary D) (x y : Cube h) :
    D 0 (x+y) = D x y := by
  simpa [double_zero,add_comm x y] using d x y x

theorem Stationary.orderDelta {D : Cube h → Cube h → ℝ} (d : Stationary D) :
    Stationary (delta D) := by
  intro x y a
  rw [delta_sum,delta_sum,eq_comm]
  apply Fintype.sum_equiv (Equiv.addRight a)
  intro u
  apply Fintype.sum_equiv (Equiv.addRight a)
  intro v
  have member (z r t : Cube h) : z ∈ strictSide D r t ↔ D z r < D z t := by simp [strictSide]
  change cut (strictSide D u v) x y = cut (strictSide D (u+a) (v+a)) (x+a) (y+a)
  simp only [cut,member,d _ _ _]

theorem Stationary.form {D : Cube h → Cube h → ℝ} (d : Stationary D) (s : Cube h) :
    quad s D = Fintype.card (Cube h) * transform (D 0) s := by
  have e (x : Cube h) : ∑ y, chi s x * chi s y * D x y = transform (D 0) s := by
    apply Fintype.sum_equiv (Equiv.addLeft x)
    intro y
    rw [Equiv.coe_addLeft,d.sum,chi_add]
  simp only [quad,e,sum_const,card_univ,nsmul_eq_mul]

theorem characters_stationary {D : Cube h → Cube h → ℝ} (m : inCone (characterCuts h) D) :
    Stationary D := by
  obtain ⟨w,_,rfl⟩ := m
  intro x y a
  unfold weighted
  apply sum_congr rfl
  intro A t
  obtain ⟨s,_,rfl⟩ := character_elim t
  rw [cut_fiber,cut_fiber,add_add_add_comm,double_zero,add_zero]

end OrderlySplits
