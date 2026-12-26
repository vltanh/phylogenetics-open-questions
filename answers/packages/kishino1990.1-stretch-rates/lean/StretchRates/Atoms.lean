module
public import StretchRates.Moments
import Mathlib.Tactic
@[expose] public noncomputable section
namespace StretchRates
open Finset
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J]

def probe (w p : I → ℝ) (S : Finset ℝ) (k : ℕ) :=
  ∑ i, w i * p i ^ k * ∏ y ∈ S, (p i - y)

theorem step (w p : I → ℝ) (S : Finset ℝ) (k : ℕ) (x : ℝ) (h : x ∉ S) :
    probe w p (insert x S) k = probe w p S (k+1) - x * probe w p S k := by
  unfold probe
  rw [mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [prod_insert h,pow_succ]; ring

theorem isolate (w p : I → ℝ) (S : Finset ℝ) (x : ℝ) (all : ∀ i, p i ∈ S) :
    probe w p (S.erase x) 0 = atom w p x * ∏ y ∈ S.erase x, (x-y) := by
  rw [probe,atom,sum_mul]
  apply sum_congr rfl
  intro i _
  by_cases h : p i = x
  · simp [h]
  · have z : ∏ y ∈ S.erase x, (p i - y) = 0 :=
      prod_eq_zero (mem_erase.mpr ⟨h,all i⟩) (sub_self _)
    simp [z,h]

theorem all_atoms (w p : I → ℝ) (v q : J → ℝ) (N : ℕ)
    (size : Fintype.card I + Fintype.card J ≤ N+1)
    (eq : ∀ k ≤ N, moment w p k = moment v q k) (x : ℝ) : atom w p x = atom v q x := by
  have test (S : Finset ℝ) (k : ℕ) (ok : S.card + k ≤ N) :
      probe w p S k = probe v q S k := by
    induction S using Finset.induction_on generalizing k with
    | empty => simpa [probe,moment,mean] using eq k (by simpa using ok)
    | @insert y S fresh ih =>
      rw [card_insert_of_notMem fresh] at ok
      rw [step _ _ _ _ _ fresh,step _ _ _ _ _ fresh,ih _ (by omega),ih _ (by omega)]
  let S := univ.image p ∪ univ.image q
  have count : S.card ≤ N+1 := by
    refine (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans ?_)
    simpa using size
  by_cases mem : x ∈ S
  · have small := card_erase_of_mem mem
    have val := test (S.erase x) 0 (by omega)
    rw [isolate _ _ _ _ (by intro i; simp [S]),
      isolate _ _ _ _ (by intro j; simp [S])] at val
    apply mul_right_cancel₀ _ val
    exact prod_ne_zero_iff.mpr fun y hy => sub_ne_zero.mpr (Ne.symm (mem_erase.mp hy).1)
  · have l (i : I) : p i ≠ x := fun he => mem (by rw [← he]; simp [S])
    have r (j : J) : q j ≠ x := fun he => mem (by rw [← he]; simp [S])
    simp [atom,l,r]

theorem transform (w p : I → ℝ) (v q : J → ℝ)
    (atoms : ∀ x, atom w p x = atom v q x) (f : ℝ → ℝ) :
    mean w (fun i => f (p i)) = mean v (fun j => f (q j)) := by
  let S := univ.image p ∪ univ.image q
  have test {K : Type} [Fintype K] (u a : K → ℝ) (all : ∀ i, a i ∈ S) :
      ∑ x ∈ S, atom u a x * f x = mean u (fun i => f (a i)) := by
    simp only [atom,sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    simp [mean,all]
  rw [← test w p (fun i => by simp [S]),← test v q (fun i => by simp [S])]
  simp_rw [atoms]

end StretchRates
