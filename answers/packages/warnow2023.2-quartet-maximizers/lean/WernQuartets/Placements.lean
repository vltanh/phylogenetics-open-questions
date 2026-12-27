module
public import WernQuartets.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace WernQuartets

private def decode {n : ℕ} (z : Σ i : Fin (n-3), Fin (i.val+2)) : Placement n :=
  ⟨if z.2.val = 0 then z.1.val + 1 else z.2.val,z.1.val + 1,decide (z.2.val = 0),
    by split <;> omega,by split <;> omega,by omega,by intro eq; rw [ite_eq_left (of_decide_eq_true eq)]⟩

private lemma decode_bij (n : ℕ) : Function.Bijective (decode (n := n)) := by
  constructor
  · rintro ⟨i,s⟩ ⟨j,t⟩ eq
    have right := congrArg Placement.rightGap eq
    simp only [decode,Nat.add_right_cancel_iff] at right
    have e : i = j := Fin.ext right
    subst j
    have left := congrArg Placement.leftGap eq
    have cherry := congrArg Placement.cherry eq
    simp only [decode,decide_eq_decide] at left cherry
    have st : s = t := by
      apply Fin.ext
      split_ifs at left <;> omega
    rw [st]
  · rintro ⟨a,b,c,ha,ab,bn,eq⟩
    let i : Fin (n-3) := ⟨b-1,by omega⟩
    have back : i.val + 1 = b := by unfold i; simp only; omega
    cases c
    · refine ⟨⟨i,⟨a,by omega⟩⟩,?_⟩
      simp [decode,back,show a ≠ 0 by omega]
    · have e := eq rfl
      subst a
      refine ⟨⟨i,⟨0,by omega⟩⟩,?_⟩
      simp [decode,back]

lemma placement_finite (n : ℕ) : Finite (Placement n) := by
  exact Finite.of_equiv _ (Equiv.ofBijective _ (decode_bij n))

private lemma sum_gaps (m : ℕ) : (∑ i ∈ Finset.range m, (i + 2)) + 1 = Nat.choose (m+2) 2 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Finset.sum_range_succ,show m.succ + 2 = (m+2).succ by omega,
      Nat.choose_succ_succ (m+2) 1,Nat.choose_one_right]
    change _ = m + 2 + (m + 2).choose 2
    omega

lemma placement_count (n : ℕ) (hn : 6 ≤ n) :
    Nat.card (Placement n) = Nat.choose (n-1) 2 - 1 := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (decode_bij n)),Nat.card_sigma]
  simp only [Nat.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i+2),show n-1 = n-3+2 by omega,← sum_gaps]
  omega

lemma plan_count {n s : ℕ} (S : Scaffold n s) :
    Nat.card ((c : Fin S.count) → Placement (S.size c)) =
      ∏ c : Fin S.count, (Nat.choose (S.size c-1) 2 - 1) := by
  rw [Nat.card_pi]
  exact Finset.prod_congr rfl fun c _ => placement_count (S.size c) (S.large c)

end WernQuartets
