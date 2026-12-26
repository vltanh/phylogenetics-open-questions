module
public import ParityTree.Face
@[expose] public noncomputable section
namespace ParityTree
open Finset

theorem left_event {p q : Table} (m : (∑ s, p s) = ∑ s, q s)
    (f : Cube → Prop) [DecidablePred f] :
    2 * (∑ s, if f s then p s - q s else 0) ≤ error p q := by
  have h (s : Cube) : 2 * (if f s then p s - q s else 0) - (p s - q s) ≤ |p s - q s| := by
    split
    · linarith [le_abs_self (p s - q s)]
    linarith [neg_le_abs (p s - q s)]
  have a := sum_le_sum (s := univ) fun s _ => h s
  rw [sum_sub_distrib,← mul_sum,sum_sub_distrib,m,sub_self,sub_zero] at a
  exact a

theorem one {p q : Table} (m : (∑ s, p s) = ∑ s, q s) (a : Cube) :
    2 * (p a - q a) ≤ error p q := by
  simpa using left_event m (fun i => i = a)

theorem pair {p q : Table} (m : (∑ s, p s) = ∑ s, q s) (a b : Cube) (h : a ≠ b) :
    2 * (p a - q a + (p b - q b)) ≤ error p q := by
  have c (i : Cube) : (if i = a ∨ i = b then p i - q i else 0) =
      (if i = a then p i - q i else 0) + (if i = b then p i - q i else 0) := by
    by_cases u : i = a
    · simp [u,h]
    simp [u]
  have g := left_event m (fun i => i = a ∨ i = b)
  simp_rw [c] at g
  rw [sum_add_distrib] at g
  simpa using g

theorem noise_total (ρ : ℝ) : (∑ s, noisy ρ s) = 1 := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool]
  simp [noisy,oddAt,low,high]
  ring

theorem contraction {α : Type} [Fintype α] (p q : α → ℝ) (f : α → Cube) :
    error (projection f p) (projection f q) ≤ error p q := by
  unfold error projection
  simp_rw [← sum_sub_distrib]
  refine le_trans (sum_le_sum (fun s _ => abs_sum_le_sum_abs _ _)) ?_
  rw [sum_comm]
  refine le_of_eq (sum_congr rfl ?_)
  intro a _
  have h (x : Cube) :
      |(if f a = x then p a else 0) - (if f a = x then q a else 0)| =
      if f a = x then |p a - q a| else 0 := by split <;> simp
  simp [h]

theorem projection_total {α : Type} [Fintype α] (p : α → ℝ) (f : α → Cube) :
    (∑ s, projection f p s) = ∑ a, p a := by
  unfold projection
  rw [sum_comm]
  simp

end ParityTree
