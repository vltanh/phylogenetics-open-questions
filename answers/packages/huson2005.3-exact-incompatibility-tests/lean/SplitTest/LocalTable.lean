module

public import SplitTest.Triangulation
public import SplitTest.CircleDefs

@[expose] public section

noncomputable section
namespace SplitTest
open Finset
open scoped Classical BigOperators

variable {n i j : ℕ} {q B : ℕ → ℕ → ℝ}

theorem product_local (T : Triangulation i j) (inside : j < n) :
    T.product (fun a b => if b < n then q a b else 0) = T.product q := by
  induction T with
  | edge => rfl
  | join _ kj _ _ l r =>
    simp only [Triangulation.product,ite_eq_left inside,l (kj.trans inside),r inside]

theorem finite_table (h : Certificate n q B) (pq : ∀ i j, j < n → 0 ≤ q i j)
    (pB : ∀ i j, i < j → j < n → 0 ≤ B i j) (ij : i < j) (inside : j < n) :
    IsGreatest {w : ℝ | ∃ T : Triangulation i j, T.product q = w} (B i j) := by
  let f (a b : ℕ) := if b < n then q a b else 0
  let g (a b : ℕ) := if a < b ∧ b < n then B a b else if b = a+1 then 1 else 0
  have eq (a b : ℕ) (ab : a < b) (bn : b < n) : g a b = B a b := by simp [g,ab,bn]
  have pf (a b : ℕ) : 0 ≤ f a b := by
    unfold f
    split
    · exact pq _ _ ‹_›
    · exact le_rfl
  have pg (a b : ℕ) : 0 ≤ g a b := by
    unfold g
    split
    · rename_i l
      exact pB _ _ l.1 l.2
    split <;> norm_num
  have up : BellmanUpper f g := by
    constructor
    · intro a
      by_cases inb : a+1 < n
      · rw [eq _ _ (by omega) inb,h.1 a inb]
      simp [g,inb]
    intro a k b ak kb
    by_cases inb : b < n
    · rw [eq _ _ ak (kb.trans inb),eq _ _ kb inb,eq _ _ (ak.trans kb) inb]
      simpa only [f,ite_eq_left inb] using h.2.1 a k b ak kb inb
    simp [f,inb,pg]
  have att : BellmanAttains f g := by
    intro a b gap
    by_cases inb : b < n
    · obtain ⟨k,ak,kb,r⟩ := h.2.2 a b gap inb
      refine ⟨k,ak,kb,?_⟩
      rw [eq _ _ ak (kb.trans inb),eq _ _ kb inb,eq _ _ (ak.trans kb) inb]
      simpa only [f,ite_eq_left inb] using r
    refine ⟨a+1,by omega,gap,?_⟩
    simp [g,f,inb,show b ≠ a+1 by omega]
  have t := bellman_exact f g pf pg up att ij
  rw [eq _ _ ij inside] at t
  simpa only [f,product_local _ inside] using t

end SplitTest
