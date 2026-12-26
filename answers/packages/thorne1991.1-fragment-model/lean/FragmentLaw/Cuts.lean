module
public import FragmentLaw.Tiles
public import FragmentLaw.Masks
@[expose] public noncomputable section
namespace FragmentLaw
open Finset Real Filter Topology
open scoped Classical Matrix

theorem segment (ρ r : ℝ) (p : 0 < ρ) (lo : 0 ≤ r) (hi : r < 1)
    (n k : ℕ) (bound : k ≤ n) :
    runWeight ρ r n k = wordMass ρ r n * cuts ρ r ^ k * (1-cuts ρ r)^(n-k) := by
  have a : 0 < r+ρ*(1-r) := by have := sub_pos.mpr hi; positivity
  have h : 1-cuts ρ r = r/(r+ρ*(1-r)) := by unfold cuts; field_simp; ring
  rw [h,runWeight,wordMass,cuts,div_pow,div_pow]
  have e : (r+ρ*(1-r))^n = (r+ρ*(1-r))^k * (r+ρ*(1-r))^(n-k) :=
    by rw [← pow_add,Nat.add_sub_of_le bound]
  rw [e,mul_pow ρ (1-r)]
  field_simp
  ring

theorem weights (ρ r : ℝ) (p : 0 < ρ) (lo : 0 ≤ r) (hi : r < 1) :
    0 < cuts ρ r ∧ cuts ρ r ≤ 1 := by
  unfold cuts
  have t := sub_pos.mpr hi
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩

theorem partition {I : Type} [Fintype I] (a : ℝ) :
    (∑ f : I → Bool, ∏ i, coin a (f i)) = 1 := by
  rw [← Fintype.prod_sum (fun _ : I => coin a)]
  simp [coin]

theorem lengthLaw {I : Type} [Fintype I] (ρ r : ℝ) (p : 0 < ρ) (lo : 0 ≤ r) (hi : r < 1) :
    (∑ f : I → Bool, runWeight ρ r (Fintype.card I) (univ.filter fun i => f i).card) =
      wordMass ρ r (Fintype.card I) := by
  have point (f : I → Bool) :
      runWeight ρ r (Fintype.card I) (univ.filter fun i => f i).card =
      wordMass ρ r (Fintype.card I) * ∏ i, coin (cuts ρ r) (f i) := by
    rw [segment ρ r p lo hi _ _ (card_filter_le _ _ |>.trans card_univ.le),mul_assoc]
    unfold coin
    have t := card_filter_add_card_filter_not (s := univ) (p := fun i => f i = true)
    rw [card_univ] at t
    rw [prod_ite,prod_const,prod_const,← t,Nat.add_sub_cancel_left]
  simp only [point,← mul_sum,partition,mul_one]

end FragmentLaw
