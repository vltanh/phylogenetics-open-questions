module
public import StretchRates.Main
import Mathlib.Tactic
@[expose] public noncomputable section
namespace StretchRates
open Finset
open scoped Classical

variable {K : ℕ}

theorem pair_sign (z : Fin K × Bool → ℝ)
    (ordered : ∀ i, z (i,false) < z (i,true))
    (sep : ∀ i j, i < j → z (i,true) < z (j,false)) (i : Fin K) (a : Bool) :
    0 < (if a then 1 else -1 : ℝ) /
      ∏ y ∈ univ.erase (i,a), (z (i,a) - z y) := by
  let f (y : Fin K × Bool) := if y = (i,a) then (1:ℝ) else z (i,a) - z y
  have eq : (∏ y ∈ univ.erase (i,a), (z (i,a) - z y)) = ∏ y, f y := by
    rw [← mul_prod_erase _ f (mem_univ (i,a)),show f (i,a) = 1 by simp [f],one_mul]
    exact prod_congr rfl fun y hy => (ite_eq_right (mem_erase.mp hy).1).symm
  rw [eq,Fintype.prod_prod_type,← mul_prod_erase _ _ (mem_univ i)]
  have h : 0 < ∏ j ∈ univ.erase i, ∏ b, f (j,b) := by
    apply prod_pos
    intro j hj
    have ne := (mem_erase.mp hj).1
    rw [Fintype.prod_bool]
    simp only [f,Prod.mk.injEq,ne,false_and,ite_false]
    rcases lt_or_gt_of_ne ne with lt|gt
    · have s := sep _ _ lt
      have m := ordered i
      have l := ordered j
      exact mul_pos (by cases a <;> linarith) (by cases a <;> linarith)
    · have s := sep _ _ gt
      have m := ordered i
      have l := ordered j
      exact mul_pos_of_neg_of_neg (by cases a <;> linarith) (by cases a <;> linarith)
  rw [Fintype.prod_bool]
  cases a
  · apply div_pos_of_neg_of_neg (by simp)
    exact mul_neg_of_neg_of_pos (by simpa [f] using sub_neg.mpr (ordered i)) h
  · apply div_pos (by simp)
    exact mul_pos (by simpa [f] using sub_pos.mpr (ordered i)) h

theorem realize {I : Type} [Fintype I] [Nonempty I] (w p : I → ℝ)
    (pos : ∀ i, 0 < w i) (ok : ∀ i, 0 < p i ∧ p i < 1/2) :
    ∃ t : ℝ, ∃ r : I → ℝ, 0 < t ∧ (∀ i, 0 < r i) ∧ mean w r = 1 ∧
      ∀ i, discord (r i) t = p i := by
  let a (i : I) := -Real.log (1-2*p i)
  have hi (i : I) : 0 < 1 - 2*p i := by linarith [(ok i).2]
  have ha (i : I) : 0 < a i :=
    neg_pos.mpr (Real.log_neg (hi i) (by linarith [(ok i).1]))
  let t := mean w a
  have ht : 0 < t := sum_pos (fun i _ => mul_pos (pos i) (ha i)) univ_nonempty
  refine ⟨t,fun i => a i / t,ht,fun i => div_pos (ha i) ht,?_,?_⟩
  · simp only [mean,← mul_div_assoc,← sum_div]
    exact div_self ht.ne'
  · intro i
    rw [discord,neg_mul,div_mul_cancel₀ _ ht.ne',show -a i = _ by exact neg_neg _,
        Real.exp_log (hi i)]
    ring


theorem indistinguishable (z : Fin K × Bool → ℝ) (hK : 0 < K)
    (unique : Function.Injective z)
    (ordered : ∀ i, z (i,false) < z (i,true))
    (sep : ∀ i j, i < j → z (i,true) < z (j,false)) :
    ∃ w v : Fin K → ℝ, Law w ∧ Law v ∧ (∀ i, 0 < w i) ∧ (∀ i, 0 < v i) ∧
      ∀ b : ℝ, ∀ xs : List Bool, xs.length + 1 < 2*K →
        score w b (observe (fun i => z (i,false))) xs =
        score v b (observe (fun i => z (i,true))) xs := by
  let : NeZero K := ⟨hK.ne'⟩
  let f (i : Fin K) (a : Bool) := ∏ y ∈ univ.erase (i,a), (z (i,a) - z y)
  let l (i : Fin K) := -1 / f i false
  let r (i : Fin K) := 1 / f i true
  have hl (i : Fin K) : 0 < l i := pair_sign z ordered sep i false
  have hr (i : Fin K) : 0 < r i := pair_sign z ordered sep i true
  have hm (k : ℕ) (small : k+1 < 2*K) :
      ∑ i, l i * z (i,false)^k = ∑ i, r i * z (i,true)^k := by
    have h := signed univ z unique.injOn k (by simp [Fintype.card_prod]; omega)
    rw [Fintype.sum_prod_type] at h
    simp only [Fintype.sum_bool] at h
    apply sub_eq_zero.mp
    rw [← sum_sub_distrib,← neg_eq_zero,← sum_neg_distrib,← h]
    apply sum_congr rfl
    intro i _
    change -(l i * z (i,false)^k - r i * z (i,true)^k) =
      z (i,true)^k / f i true + z (i,false)^k / f i false
    unfold l r
    ring
  let t := ∑ i, l i
  have mass : ∑ i, r i = t := by simpa [t] using (hm 0 (by omega)).symm
  have ht : 0 < t := sum_pos (fun i _ => hl i) univ_nonempty
  have a (i : Fin K) := div_pos (hl i) ht
  have d (i : Fin K) := div_pos (hr i) ht
  refine ⟨fun i => l i / t,fun i => r i / t,⟨fun i => (a i).le,?_⟩,
    ⟨fun i => (d i).le,?_⟩,a,d,?_⟩
  · rw [← sum_div]
    exact div_self ht.ne'
  · rw [← sum_div,mass,div_self ht.ne']
  · intro b xs short
    apply words _ _ _ _ b xs.length _ xs le_rfl
    intro k hk
    simp only [moment,mean,div_mul_eq_mul_div,← sum_div,hm k (by omega)]

end StretchRates
