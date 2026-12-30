module

public import MixedTopology.RiskDefs
public import MixedTopology.Sampling

@[expose] public noncomputable section

namespace MixedTopology.Proof
open Finset

theorem iid_total {I : Type*} [Fintype I] (a : I → ℝ) (s : ℕ) :
    (∑ x : Fin s → I, iid a x) = (∑ i, a i)^s := by
  have e := Fintype.prod_sum (κ := fun _ : Fin s => I) (fun _ i => a i)
  simpa only [iid,prod_const,card_univ,Fintype.card_fin] using e.symm

theorem iid_law {I : Type*} [Fintype I] (p : I → ℝ) (hp : Law p) (s : ℕ) :
    Law (fun x : Fin s → I => iid p x) := by
  refine ⟨fun x => prod_nonneg fun i _ => hp.1 _,?_⟩
  rw [iid_total,hp.2,one_pow]

theorem posterior_law {I J : Type*} [Fintype I] (w : I → ℝ) (p : I → J → ℝ)
    (hw : Law w) (hp : ∀ i j, 0 ≤ p i j) (j : J) (h : 0 < evidence w p j) :
    Law (posterior w p j) := by
  refine ⟨fun i => div_nonneg (mul_nonneg (hw.1 i) (hp i j)) h.le,?_⟩
  unfold posterior
  rw [← sum_div]
  exact div_self h.ne'

theorem posterior_balance {I J : Type*} [Fintype I] [Fintype J] (w : I → ℝ)
    (p : I → J → ℝ) (hw : Law w) (hp : ∀ i, Law (p i)) :
    Law (evidence w p) ∧ ∀ i j, posterior w p j i * evidence w p j = w i * p i j := by
  refine ⟨pass_law w p hw hp, ?_⟩
  intro i j
  have h : 0 ≤ w i * p i j := mul_nonneg (hw.1 _) ((hp i).1 j)
  have he : w i * p i j ≤ evidence w p j :=
    single_le_sum (f := fun u => w u * p u j)
      (fun u _ => mul_nonneg (hw.1 _) ((hp u).1 j)) (mem_univ i)
  by_cases h0 : evidence w p j = 0
  · exact (mul_eq_zero_of_right _ h0).trans (le_antisymm h (he.trans_eq h0))
  · exact div_mul_cancel₀ _ h0

theorem posterior_best {I J : Type*} [Fintype I] (w : I → ℝ)
    (p : I → J → ℝ) (j : J) (h : 0 < evidence w p j) (i : I) :
    (∀ k, posterior w p j k ≤ posterior w p j i) ↔ ∀ k, w k * p k j ≤ w i * p i j := by
  simp only [posterior, div_le_div_iff_of_pos_right h]

end MixedTopology.Proof
