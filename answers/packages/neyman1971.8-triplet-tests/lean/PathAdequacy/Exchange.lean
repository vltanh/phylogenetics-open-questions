module
public import PathAdequacy.Stats
import Mathlib.Tactic
@[expose] public noncomputable section
namespace PathAdequacy
open Finset
open scoped Classical

variable {n m : ℕ}

theorem switched (i l : Fin m) (x : Sample n m) :
    swapEnds i l (swapEnds i l x) = x := by
  funext k
  simp [swapEnds]

theorem apart (j : Fin n) (i l : Fin m) (x : Sample n m)
    (a : span j (x i)) (b : loopAt j (x l)) : i ≠ l := by
  intro eq
  subst l
  exact a.1.ne b.1

theorem otherEnds (i l k : Fin m) (x : Sample n m) (p : k ≠ i) (q : k ≠ l) :
    swapEnds i l x k = x k := by
  simp [swapEnds,Equiv.swap_apply_of_ne_of_ne p q]

theorem two_terms {M : Type} [AddCommMonoid M] (i l : Fin m) (ne : i ≠ l)
    (f : Fin m → M) :
    ∑ k, f k = f i + f l + ∑ k ∈ (univ.erase i).erase l, f k := by
  rw [← add_sum_erase univ f (mem_univ i),← add_sum_erase (univ.erase i) f
    (mem_erase.mpr ⟨ne.symm,mem_univ l⟩),add_assoc]

theorem transfer (i l : Fin m) (x : Sample n m) (ne : i ≠ l) (p : Obs n → Prop) :
    let y := swapEnds i l x
    tally p x + (if p (y i) then 1 else 0) + (if p (y l) then 1 else 0) =
    tally p y + (if p (x i) then 1 else 0) + (if p (x l) then 1 else 0) := by
    intro y
    unfold tally
    rw [two_terms i l ne,two_terms i l ne (fun k => if p (y k) then 1 else 0)]
    have rem : (∑ k ∈ (univ.erase i).erase l, if p (x k) then 1 else 0) =
        ∑ k ∈ (univ.erase i).erase l, if p (y k) then 1 else 0 := by
      apply sum_congr rfl
      intro k hk
      rw [show y k = x k from otherEnds i l k x
        (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1]
    rw [rem]
    ac_rfl

theorem shifted (j : Fin n) (i l : Fin m) (x : Sample n m) (a : span j (x i))
    (b : loopAt j (x l)) :
    let y := swapEnds i l x
    tally (span j) x = tally (span j) y + 1 ∧
    tally (loopAt j) x = tally (loopAt j) y + 1 ∧
    tally (into j) y = tally (into j) x + 1 ∧
    tally (fromAt j) y = tally (fromAt j) x + 1 := by
  intro y
  have ne := apart j i l x a b
  have transfer := transfer i l x ne
  have yi : swapEnds i l x i = ((x i).1, j) := by simp [swapEnds,b.2]
  have yl : swapEnds i l x l = (j,(x i).2) := by simp [swapEnds,b.1]
  have s := transfer (span j)
  have o := transfer (loopAt j)
  have r := transfer (into j)
  have u := transfer (fromAt j)
  simp only [yi,yl,span,loopAt,into,fromAt,a.1,a.2,b.1,b.2,a.1.ne,a.2.ne',
    lt_self_iff_false,and_self,false_and,ite_true,ite_false,and_false] at s o r u
  exact ⟨by simpa [add_comm] using s,by simpa [add_comm] using o,
    by simpa [add_comm] using r.symm,by simpa [add_comm] using u.symm⟩

theorem edge_product (w : Obs n → ℝ) (hn : ∀ a, 0 ≤ w a) (hw : LocalBound w)
    (j : Fin n) (i l : Fin m) (x : Sample n m) (a : span j (x i)) (b : loopAt j (x l)) :
    2 * productLaw w x ≤ productLaw w (swapEnds i l x) := by
  have ne := apart j i l x a b
  let y := swapEnds i l x
  let U := (univ.erase i).erase l
  have factor (z : Sample n m) :
      productLaw w z = w (z i) * w (z l) * ∏ k ∈ U, w (z k) := by
    rw [productLaw,← mul_prod_erase univ _ (mem_univ i),← mul_prod_erase (univ.erase i) _
      (mem_erase.mpr ⟨ne.symm,mem_univ l⟩),mul_assoc]
  have same : (∏ k ∈ U, w (x k)) = ∏ k ∈ U, w (y k) := by
    apply prod_congr rfl
    intro k hk
    exact congrArg w (otherEnds i l k x (mem_erase.mp (mem_erase.mp hk).2).1
      (mem_erase.mp hk).1).symm
  change _ ≤ productLaw w y
  rw [factor x,factor y,same,← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun k _ => hn _)
  have yi : y i = ((x i).1,j) := by simp [y,swapEnds,b.2]
  have yl : y l = (j,(x i).2) := by simp [y,swapEnds,b.1]
  rw [yi,yl,show x l = (j,j) from Prod.ext b.1 b.2]
  exact hw _ _ _ a.1 a.2

end PathAdequacy
