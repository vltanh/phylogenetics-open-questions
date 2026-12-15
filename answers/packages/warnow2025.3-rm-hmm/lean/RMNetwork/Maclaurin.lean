module
public import RMNetwork.LogDet
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RMLogDet
open Finset Filter
open scoped Classical

private lemma prodMean {ι : Type} (s : Finset ι) (hs : 0 < s.card)
    (p : ι → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i) :
    (∏ i ∈ s, p i) ≤ ((∑ i ∈ s, p i) / (s.card:ℝ)) ^ s.card := by
  have hc : 0 < (s.card:ℝ) := by positivity
  have h := Real.geom_mean_le_arith_mean s (fun _ => 1) p (fun _ _ => zero_le_one)
    (by simpa using hc) hp
  simp only [sum_const,nsmul_eq_mul,mul_one,one_mul,Real.rpow_one] at h
  have nn := prod_nonneg hp
  have bound := pow_le_pow_left₀ (Real.rpow_nonneg nn _) h s.card
  rwa [← Real.rpow_mul_natCast nn, inv_mul_cancel₀ hc.ne', Real.rpow_one] at bound

private lemma lastMean (n : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a^n * b ≤ (((n:ℝ)*a + b) / (n+1)) ^ (n+1) := by
  let f (i : ℕ) := if i = n then b else a
  have h := prodMean (range (n+1)) (by simp) f (fun i _ => by unfold f; split <;> assumption)
  have eq (i : ℕ) (hi : i ∈ range n) : f i = a := ite_eq_right (mem_range.mp hi).ne
  rw [prod_range_succ,sum_range_succ,prod_congr rfl eq,sum_congr rfl eq] at h
  simpa [f] using h

private lemma appendMean (m : ℕ) (hm : 0 < m) (s x : ℝ) (hs : 0 ≤ s) (hx : 0 ≤ x) :
    (s / m)^m + x * (m * (s / m)^(m-1)) ≤
      ((m:ℝ) + 1) * ((x+s)/((m:ℝ)+1))^m := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  simp only [Nat.succ_eq_add_one,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  let a := s / ((n:ℝ)+1)
  let b := (a + ((n:ℝ)+1)*x) / ((n:ℝ)+1+1)
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have av : ((n:ℝ)*a + b) / ((n:ℝ)+1) = (x+s) / ((n:ℝ)+1+1) := by
    unfold b a
    field_simp
    ring
  change a^(n+1) + x * (((n:ℝ)+1) * a^n) ≤ _
  calc
    _ = ((n:ℝ)+1+1) * (a^n * b) := by
      unfold b
      rw [pow_succ]
      field_simp
    _ ≤ _ := by
      rw [← av]
      exact mul_le_mul_of_nonneg_left (lastMean n a b ha hb) (by positivity)

private lemma inserted {ι : Type} [DecidableEq ι] (s : Finset ι) (a : ι) (ha : a ∉ s)
    (p : ι → ℝ) :
    (∑ i ∈ insert a s, ∏ j ∈ (insert a s).erase i, p j) =
      (∏ j ∈ s, p j) + p a * (∑ i ∈ s, ∏ j ∈ s.erase i, p j) := by
  rw [sum_insert ha,erase_insert ha,mul_sum]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have ne : a ≠ i := fun e => ha (e ▸ hi)
  rw [erase_insert_of_ne ne,prod_insert (notMem_mono (erase_subset _ _) ha)]

private lemma omittedBound {ι : Type} [DecidableEq ι] (s : Finset ι)
    (hs : s.Nonempty) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) :
    (∑ i ∈ s, ∏ j ∈ s.erase i, p j) ≤
      (s.card:ℝ) * ((∑ i ∈ s, p i) / (s.card:ℝ))^(s.card-1) := by
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl|hne
    · simp
    have hc := card_pos.mpr hne
    rw [inserted s a ha,card_insert_of_notMem ha,sum_insert ha,Nat.add_sub_cancel,
      Nat.cast_add,Nat.cast_one]
    exact (add_le_add (prodMean s hc p (fun i _ => hp i))
      (mul_le_mul_of_nonneg_left (ih hne) (hp a))).trans
        (appendMean s.card hc _ (p a) (sum_nonneg fun i _ => hp i) (hp a))

theorem mass_maclaurin {k : ℕ} (alphabet : 2 ≤ k) (p : Fin k → ℝ)
    (hp : ∀ j, 0 ≤ p j) (hm : ∑ j, p j = 1) :
    (∑ i, ∏ j ∈ univ.erase i, p j) ≤ (k : ℝ) / (k : ℝ)^(k-1) := by
  have hs : (univ : Finset (Fin k)).Nonempty := ⟨⟨0,by omega⟩,mem_univ _⟩
  have bound := omittedBound univ hs p hp
  rw [card_univ,Fintype.card_fin,hm,div_pow,one_pow,← mul_div_assoc,mul_one] at bound
  exact bound

end RMLogDet
