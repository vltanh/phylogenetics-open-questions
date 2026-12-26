module
public import PDCoverage.Stopped
public import PDCoverage.IDefs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace PDCoverage
open Finset
open scoped Classical

theorem independent {I C : Type*} [Fintype I] [DecidableEq I] [Fintype C]
    (p : C → ℚ) (norm : ∑ z, p z = 1) (S T : Finset I) (sep : Disjoint S T)
    (f g : C → ℚ) :
    iid p (fun x => (∏ i ∈ S, f (x i)) * ∏ i ∈ T, g (x i)) =
      (∑ z, p z * f z) ^ S.card * (∑ z, p z * g z) ^ T.card := by
  let h (i : I) (z : C) := (if i ∈ S then f z else 1) * (if i ∈ T then g z else 1)
  have a (x : I → C) : (∏ i ∈ S, f (x i)) * (∏ i ∈ T, g (x i)) =
      ∏ i, h i (x i) := by
    simp only [h,prod_mul_distrib]
    simp
  unfold iid
  simp_rw [a,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : I) (z : C) => p z * h i z)]
  have b (i : I) : (∑ z, p z * h i z) =
      (if i ∈ S then ∑ z, p z * f z else 1) * (if i ∈ T then ∑ z, p z * g z else 1) := by
    by_cases s : i ∈ S
    · have t := disjoint_left.mp sep s
      simp [h,s,t]
    by_cases t : i ∈ T <;> simp [s,t,h,norm]
  simp_rw [b]
  rw [prod_mul_distrib]
  simp

theorem avoidProduct {I C : Type*} [DecidableEq I] [DecidableEq C]
    (P S : Finset I) (sub : S ⊆ P) (D : Finset C) (x : I → C) :
    avoids S (P.filter fun i => x i ∈ D) = ∏ i ∈ S, (if x i ∈ D then (0:ℚ) else 1) := by
  by_cases a : Disjoint S (P.filter fun i => x i ∈ D)
  · rw [avoids,ite_eq_left a]
    symm
    exact prod_eq_one fun i hi => ite_eq_right (fun t => disjoint_left.mp a hi
      (mem_filter.mpr ⟨sub hi,t⟩))
  obtain ⟨i,hi,hi'⟩ := not_disjoint_iff.mp a
  rw [avoids,ite_eq_right a]
  symm
  apply prod_eq_zero hi
  exact ite_eq_left (mem_filter.mp hi').2

theorem iidMean {I C : Type*} [Fintype I] [DecidableEq I] [Fintype C]
    (p : C → ℚ) (P : Finset I) (m : ℕ) (fit : m ≤ P.card)
    (f : (I → C) → Finset I → ℚ) (v : ℚ)
    (h : ∀ S ∈ P.powersetCard m, iid p (fun x => f x S) = v) :
    iid p (fun x => average P m (f x)) = v := by
  have nz : (P.card.choose m : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos fit).ne'
  unfold iid at h
  unfold iid average
  simp_rw [← mul_div_assoc,mul_sum]
  rw [← sum_div,sum_comm,sum_congr rfl h]
  simp [nz]

theorem iidUnit {I C : Type*} [Fintype I] [DecidableEq I] [Fintype C]
    (p : C → ℚ) (norm : ∑ z, p z = 1) :
    (∑ x : I → C, ∏ i, p (x i)) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : I) (z : C) => p z)]
  simp [norm]

theorem iidSum {I E C : Type*} [Fintype I] [DecidableEq I] [Fintype C]
    (p : C → ℚ) (es : Finset E) (f : E → (I → C) → ℚ) :
    iid p (fun x => ∑ e ∈ es, f e x) = ∑ e ∈ es, iid p (f e) := by
  simp only [iid,mul_sum]
  exact sum_comm

theorem iidComplement {I C : Type*} [Fintype I] [DecidableEq I] [Fintype C]
    (p : C → ℚ) (norm : ∑ z, p z = 1) (f : (I → C) → ℚ) :
    iid p (fun x => 1 - f x) = 1 - iid p f := by
  simp only [iid,mul_sub,mul_one,sum_sub_distrib,iidUnit p norm]

theorem complementMass {C : Type*} [Fintype C] [DecidableEq C]
    (p : C → ℚ) (norm : ∑ z, p z = 1) (B : Finset C) :
    (∑ z, p z * (if z ∈ B then 0 else 1)) = 1 - ∑ z ∈ B, p z := by
  rw [← sum_add_sum_compl B p] at norm
  have a : (∑ z, p z * (if z ∈ B then 0 else 1)) = ∑ z ∈ Bᶜ, p z := by
    rw [show Bᶜ = univ.filter (fun z => z ∉ B) by ext; simp, sum_filter]
    simp
  linarith

end PDCoverage
