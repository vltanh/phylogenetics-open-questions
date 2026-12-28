module

public import FixedLeafSymmetry.Defs

set_option autoImplicit false

@[expose] public section

namespace FixedLeafSymmetry
namespace Proof
open Finset Relation

variable {V : Type*} {A B : Type*}

/-- Acting freely on the incoming orders gives an order dividing 2^r. `lem:action` -/
theorem parent_order_divisibility (G X : Type*) [Group G] [Fintype G] [Fintype X]
    [MulAction G X] (r : ℕ) (horders : Fintype.card X = 2 ^ r)
    (hfree : ∀ (g : G) (x : X), g • x = x → g = 1) :
    Fintype.card G ∣ 2 ^ r := by
  have hstab : ∀ x : X, MulAction.stabilizer G x = ⊥ := by
    intro x
    exact (Subgroup.eq_bot_iff_forall _).2 fun g h => hfree g x h
  rw [← horders, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    Nat.card_congr (MulAction.selfEquivOrbitsQuotientProd hstab), Nat.card_prod]
  exact dvd_mul_left _ _

/-- The port-pairing bound on the weight gives an unweighted count bound. `lem:port` -/
theorem port_pairing_count [Fintype V] (n r : ℕ) (autOrder : V → ℕ)
    (hgroups : ∀ v, 0 < autOrder v ∧ autOrder v ≤ 2 ^ r)
    (hlabelled : weightSum autOrder * (2 : ℚ) ^ (treeCount n r + r) *
      ((treeCount n r).factorial : ℚ) * (r.factorial : ℚ) ≤ (arcCount n r).factorial) :
    Fintype.card V * 2 ^ treeCount n r * (treeCount n r).factorial * r.factorial ≤
      (arcCount n r).factorial := by
  have h : (Fintype.card V : ℚ) ≤ weightSum autOrder * 2 ^ r := by
    rw [weightSum, Finset.sum_mul]
    calc
      _ = ∑ _ : V, (1 : ℚ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun v _ => by
        obtain ⟨hpos, hb⟩ := hgroups v
        rw [one_div, inv_mul_eq_div]
        exact (one_le_div (by positivity)).mpr (by exact_mod_cast hb)
  rw [add_comm, pow_add, ← mul_assoc] at hlabelled
  exact_mod_cast le_trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h (show (0 : ℚ) ≤ 2 ^ treeCount n r by positivity))
      (show (0 : ℚ) ≤ ((treeCount n r).factorial : ℚ) by positivity))
      (show (0 : ℚ) ≤ (r.factorial : ℚ) by positivity)) hlabelled

/-- Recovering the cross-arc permutation proves the factorial lower bound. `lem:permutation` -/
theorem permutation_family_count (A : Type*) [Fintype A] (k : ℕ)
    (twoChains : Equiv.Perm (Fin k) → A) (recover : Function.Injective twoChains) :
    k.factorial ≤ Fintype.card A := by
  simpa [Fintype.card_perm] using Fintype.card_le_of_injective twoChains recover

/-- `lem:mult` -/
theorem gadget_multiplicity_count (m c : ℕ) (hm : 0 < m) :
    (arcMultiplicities m c).card = (m + c - 1).choose c := by
  classical
  have : NeZero m := ⟨hm.ne'⟩
  let s := (Finset.univ : Finset (Fin m))
  suffices (arcMultiplicities m c).card = (s.finsuppAntidiag c).card by
    simpa [s, Finset.card_finsuppAntidiag_nat_eq_choose] using this
  apply Finset.card_bij (fun h _ => Finsupp.equivFunOnFinite.symm (fun i => (h i).val))
  · intro h hh
    simpa [Finset.mem_finsuppAntidiag, s, arcMultiplicities] using hh
  · intro a _ b _ e
    exact funext fun i => Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective e) i)
  · intro f hf
    have es := (Finset.mem_finsuppAntidiag.mp hf).1
    have bound (i : Fin m) : f i ≤ c :=
      (Finset.single_le_sum (f := fun i => f i) (fun i _ => Nat.zero_le _) (Finset.mem_univ i)).trans
        es.le
    refine ⟨fun i => ⟨f i, Nat.lt_succ_of_le (bound i)⟩, ?_, ?_⟩
    · simpa [arcMultiplicities] using es
    · ext i
      simp

/-- Distinct base networks and arc multiplicities have distinct expansions. `lem:family` -/
theorem gadget_family_count (A B : Type*) [Fintype A] [Fintype B]
    (m c : ℕ) (hm : 0 < m)
    (insert : A × {x // x ∈ arcMultiplicities m c} → B)
    (recover : Function.Injective insert) :
    Fintype.card B ≥ (m + c - 1).choose c * Fintype.card A := by
  have h := Fintype.card_le_of_injective insert recover
  rw [Fintype.card_prod, Fintype.card_coe, gadget_multiplicity_count m c hm, mul_comm] at h
  exact h

/-- Count marked vertical insertions by the base and resulting network. `lem:marks` -/
theorem weighted_growth_step [Fintype A] [Fintype B] (n r : ℕ)
    (autA marksA : A → ℕ) (autB marksB : B → ℕ)
    (hposA : ∀ a, 0 < autA a) (hposB : ∀ b, 0 < autB b)
    (hinput : ∀ a, (arcCount n r).choose 2 ≤ marksA a)
    (houtput : ∀ b, marksB b ≤ 2 * (r + 1))
    (hmarks : markedWeightSum autA marksA = markedWeightSum autB marksB) :
    (((arcCount n r).choose 2 : ℕ) : ℚ) * weightSum autA ≤
      2 * ((r + 1 : ℕ) : ℚ) * weightSum autB := by
  calc
    _ ≤ markedWeightSum autA marksA := by
      rw [weightSum, markedWeightSum, Finset.mul_sum]
      exact Finset.sum_le_sum fun a _ => by
        have ha := hposA a
        rw [← mul_div_assoc, mul_one]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hinput a) (by positivity)
    _ = _ := hmarks
    _ ≤ _ := by
      rw [weightSum, markedWeightSum, Finset.mul_sum]
      exact Finset.sum_le_sum fun b _ => by
        have hb := hposB b
        rw [← mul_div_assoc, mul_one]
        exact div_le_div_of_nonneg_right (by exact_mod_cast houtput b) (by positivity)

/-- Normalized marked weight under the reciprocal-automorphism law. `lem:contract` -/
theorem contractible_gadget_weight (Wsmall Wlarge Wmarked : ℚ) (m g : ℕ)
    (hWlarge : 0 < Wlarge) (hg : 0 < g)
    (hmark : (g : ℚ) * Wmarked = (m : ℚ) * Wsmall) :
    Wmarked / Wlarge = (m : ℚ) * Wsmall / ((g : ℚ) * Wlarge) := by
  rw [← hmark]
  field_simp

end Proof
end FixedLeafSymmetry
