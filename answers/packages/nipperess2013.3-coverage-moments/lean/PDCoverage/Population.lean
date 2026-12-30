module
public import PDCoverage.Independence
import Mathlib.Tactic
@[expose] public noncomputable section
namespace PDCoverage
open Finset
open scoped Classical

theorem heldMiss {I C : Type*} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    (p : C → ℚ) (norm : ∑ z, p z = 1) (P S : Finset I) (a : I)
    (sub : S ⊆ P) (free : a ∉ S) :
    iid p (fun x => avoids S (sameCategory P x a)) = ∑ z, p z * (1 - p z)^S.card := by
  have h (x : I → C) : avoids S (sameCategory P x a) =
      ∑ z, (∏ i ∈ ({a} : Finset I), if x i = z then (1:ℚ) else 0) *
        ∏ i ∈ S, if x i ∈ ({z} : Finset C) then (0:ℚ) else 1 := by
    have b := avoidProduct P S sub {x a} x
    simp at b
    simp [sameCategory,b,ite_mul]
  simp_rw [h]
  rw [iidSum]
  apply sum_congr rfl
  intro z _
  have d : Disjoint ({a} : Finset I) S := by simpa
  have r := independent p norm {a} S d (fun y => if y = z then 1 else 0)
    (fun y => if y ∈ ({z} : Finset C) then 0 else 1)
  rw [complementMass p norm] at r
  simpa using r

theorem coverageUnbiased {I C : Type*} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    (p : C → ℚ) (norm : ∑ z, p z = 1)
    (P : Finset I) (m : ℕ) (fit : m < P.card) :
    iid p (fun x => heldOutCoverage P x m) = 1 - ∑ z, p z * (1 - p z)^m := by
  have a (i : I) (hi : i ∈ P) :
      iid p (fun x => average (P.erase i) m (fun S => avoids S (sameCategory P x i))) =
        ∑ z, p z * (1 - p z)^m := by
    apply iidMean p (P.erase i) m (by rw [card_erase_of_mem hi]; omega)
    intro S hs
    obtain ⟨u,r⟩ := mem_powersetCard.mp hs
    have t : i ∉ S := fun b => (mem_erase.mp (u b)).1 rfl
    rw [heldMiss p norm P S i (u.trans (erase_subset _ _)) t,r]
  unfold heldOutCoverage
  rw [iidComplement p norm]
  have nz : (P.card:ℚ) ≠ 0 := by exact_mod_cast (Nat.zero_le m |>.trans_lt fit).ne'
  have k (f : (I → C) → ℚ) : iid p (fun x => f x / (P.card:ℚ)) =
      iid p f / P.card := by simp only [iid,← mul_div_assoc,sum_div]
  rw [k,iidSum,sum_congr rfl a]
  simp [nz]

theorem rootedUnbiased {I E C : Type*} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    (p : C → ℚ) (norm : ∑ z, p z = 1)
    (P : Finset I) (m : ℕ) (fit : m ≤ P.card) (es : Finset E)
    (l : E → ℚ) (D : E → Finset C) :
    iid p (fun x => average P m (pd es l
      (fun e => rootedRequired (P.filter fun i => x i ∈ D e)))) =
        ∑ e ∈ es, l e * (1 - (1 - ∑ z ∈ D e, p z)^m) := by
  apply iidMean p P m fit
  intro S hs
  obtain ⟨sub,size⟩ := mem_powersetCard.mp hs
  unfold pd
  rw [iidSum]
  apply sum_congr rfl
  intro e _
  have a (x : I → C) : hits S (rootedRequired (P.filter fun i => x i ∈ D e)) =
      1 - ∏ i ∈ S, if x i ∈ D e then (0:ℚ) else 1 := by
    rw [← avoidProduct P S sub]
    by_cases t : Disjoint S (P.filter fun i => x i ∈ D e) <;> simp [rootedRequired,hits,avoids,t]
  have h (f : (I → C) → ℚ) : iid p (fun x => l e * f x) = l e * iid p f := by
    unfold iid
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp_rw [a]
  rw [h,iidComplement p norm]
  have b := independent p norm S ∅ (disjoint_empty_right S)
    (fun z => if z ∈ D e then 0 else 1) (fun _ => 1)
  rw [complementMass p norm,size] at b
  simp only [prod_empty,mul_one,card_empty,pow_zero] at b
  rw [b]

end PDCoverage
