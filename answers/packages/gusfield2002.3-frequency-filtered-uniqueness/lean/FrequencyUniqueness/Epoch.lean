module

public import FrequencyUniqueness.EpochDefs
public import FrequencyUniqueness.Rare

public section
noncomputable section
namespace FrequencyUniqueness
open Finset
attribute [local instance] Classical.propDecidable

theorem solo_eq (N k : ℕ) (hk : 2 ≤ k) (h : k ≤ N) :
    solo N k = (k : ℝ)*(k-1) / ((N : ℝ)*(N-1)) := by
  unfold solo
  induction N, h using Nat.le_induction with
  | base =>
    have he : 1 < (k:ℝ) := by exact_mod_cast (show 1 < k from hk)
    rw [Ioc_self,prod_empty,div_self (by positivity)]
  | succ N h ih =>
    have he : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N from hk.trans h)
    rw [prod_Ioc_succ_top h, ih, Nat.cast_add_one,add_sub_cancel_right]
    field_simp
    ring

theorem apart_eq (k : ℕ) (hk : 2 ≤ k) :
    apart k = ((k:ℝ)+1)/(3*(k-1)) := by
  unfold apart
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have he : 1 < (k:ℝ) := by exact_mod_cast (show 1 < k from hk)
    rw [prod_Ioc_succ_top hk,ih,Nat.cast_add_one]
    rw [add_sub_cancel_right]
    field_simp
    ring

theorem ambiguity_nonneg {n m : ℕ} {P : Matrix n m → ℝ} (h : MatrixLaw P) :
    0 ≤ ambiguity P := by
  apply sum_nonneg
  intro H _
  split
  · exact h.nonneg _
  · exact le_rfl

private theorem witness_le {n m : ℕ} {P : Matrix n m → ℝ} (h : MatrixLaw P)
    (c d : Fin m) (ne : c ≠ d) :
    (∑ i, ∑ H, if witness H i c d then P H else 0) ≤ ambiguity P := by
  rw [sum_comm]
  apply sum_le_sum
  intro H _
  by_cases supported : 0 < P H
  · by_cases exists_w : ∃ i, witness H i c d
    · obtain ⟨i, hi⟩ := exists_w
      have bad := private_separation H (h.compatible H supported) i c d ne hi.1 hi.2
      rw [ite_eq_left bad,sum_eq_single i]
      · rw [ite_eq_left hi]
      · intro j _ ne
        apply ite_eq_right
        intro hj
        exact ne (congrArg Prod.fst ((hi.1 _).mp ((hj.1 _).mpr rfl)))
      · simp
    · push Not at exists_w
      simp only [exists_w, ↓reduceIte, sum_const_zero]
      split
      · exact supported.le
      · exact le_rfl
  · have zero := le_antisymm (le_of_not_gt supported) (h.nonneg H)
    simp [zero]

theorem epoch_bound {n m : ℕ} (hn : 2 ≤ n) (k : ℕ) (hlo : n < k) (hhi : k ≤ 2*n)
    {P : Matrix n m → ℝ} (h : MatrixLaw P) (e : EpochMarginal k P) :
    1/12 ≤ ((k:ℝ)+1)/(6*(2*n-1)) ∧ ((k:ℝ)+1)/(6*(2*n-1)) ≤ ambiguity P := by
  obtain ⟨c,d,ne,prob⟩ := e
  have hN : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n from hn)
  have hK : (n:ℝ) < k := by exact_mod_cast hlo
  have kp : 1 < (k:ℝ) := hN.trans hK
  have np : 1 < 2*(n:ℝ) := by linarith
  constructor
  · field_simp
    linarith
  · apply le_trans _ (witness_le h c d ne)
    simp_rw [prob]
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,solo_eq _ _ (by omega) hhi,
      apart_eq _ (by omega)]
    push_cast
    apply le_of_eq
    field_simp
    norm_num

end FrequencyUniqueness
