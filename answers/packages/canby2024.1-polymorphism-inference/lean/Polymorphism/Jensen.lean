module
public import Polymorphism.Features
@[expose] public noncomputable section
namespace Polymorphism
open Finset Filter Topology

variable {I : Type} [Fintype I]

lemma tangent {K : I → I → ℝ} (pos : Positive K) (f g : I → ℝ) :
    bil K f g + bil K g f ≤ bil K f f + bil K g g := by
  have h := pos (fun x => f x - g x)
  have eq : bil K (fun x => f x - g x) (fun x => f x - g x) =
      bil K f f + bil K g g - (bil K f g + bil K g f) := by
    simp only [bil,← sum_add_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  rw [eq] at h
  exact sub_nonneg.mp h

lemma bilFirst (K : I → I → ℝ) (P Q : Matrix I I ℝ) (a : I) (f : I → ℝ) :
    bil K (fun i => (P * Q) a i) f = avg P (fun b => bil K (Q b) f) a := by
  simp only [bil,avg,Matrix.mul_apply,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm (f := fun b x => ∑ y, P a b * (Q b x * (f y * K x y)))]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]

lemma bilSecond (K : I → I → ℝ) (P Q : Matrix I I ℝ) (a : I) (f : I → ℝ) :
    bil K f (fun i => (P * Q) a i) = avg P (fun b => bil K f (Q b)) a := by
  have flip (g h : I → ℝ) : bil K g h = bil (fun x y => K y x) h g := by
    unfold bil
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp_rw [flip]
  exact bilFirst _ _ _ _ _

lemma jensen [DecidableEq I] (K : I → I → ℝ) (pos : Positive K)
    (P Q : Matrix I I ℝ) (hp : P ∈ Matrix.rowStochastic ℝ I) (a : I) :
    bil K ((P * Q) a) ((P * Q) a) ≤ avg P (fun b => bil K (Q b) (Q b)) a := by
  let f := (P * Q) a
  have h := avg_mono (P := P) (fun _ _ => Matrix.nonneg_of_mem_rowStochastic hp)
    (f := fun b => bil K (Q b) f + bil K f (Q b))
    (g := fun b => bil K (Q b) (Q b) + bil K f f) (fun b => tangent pos (Q b) f) a
  have add (F G : I → ℝ) : avg P (fun b => F b + G b) a = avg P F a + avg P G a := by
    simp [avg,mul_add,sum_add_distrib]
  rw [add,add,← bilFirst,← bilSecond] at h
  have one : avg P (fun _ => bil K f f) a = bil K f f := by
    unfold avg
    rw [← sum_mul, Matrix.sum_row_of_mem_rowStochastic hp, one_mul]
  rw [one] at h
  change bil K f f + bil K f f ≤ _ + bil K f f at h
  exact le_of_add_le_add_right h

variable {B : ℕ}

lemma twinBil (r : Rates) (t : ℝ) (F : State B → State B → ℝ) (x : State B) :
    twin r t 0 0 F x = bil F (cleanTransition r 0 t x) (cleanTransition r 0 t x) := by
  simp only [twin,avg,bil,mul_sum,mul_assoc]

lemma waitSplit (r : Rates) (kind : Similarity) (k : ℕ) {t : ℝ}
    (ht : 0 ≤ t) (u : ℝ) (x : State B) :
    twin r (t+u) 0 0 (masked kind k) x ≤
      avg (cleanTransition r 0 t) (twin r u 0 0 (masked kind k)) x := by
  change _ ≤ avg (cleanTransition r 0 t) (fun b => twin r u 0 0 (masked kind k) b) x
  simp_rw [twinBil,cleanComp]
  exact jensen _ (maskPos kind k) _ _ (cleanOK r 0 ht) x

end Polymorphism
