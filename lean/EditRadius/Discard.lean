module

public import EditRadius.Strings

@[expose] public noncomputable section

namespace EditRadius

open Finset

/-- **Lemma 21** (`lem:reward`). The number of successful tests on a choice word is the base reward plus the earned edge rewards. -/
theorem choice_count (k : ℕ) (V : Finset ℕ) (G : Edges) (f : ℕ → ℕ)
    (hf : assignment (k+1) V f) :
    ballCount (k+1) (k+1) (choiceText f) (instanceRows k V G) =
      (k+1)*multiplicity (k+1) (edgeList k V G) + earned (edgeList k V G) f := by
  let E := edgeList k V G
  rw [← row_reward hf E _ (padding (k+1) E)]
  calc
    _ = ∑ r ∈ instanceRows k V G,
        if edit (k+1) (k+1) (choiceText f) (rowText r) < k+1 then 1 else 0 := by
      rw [sum_boole,Nat.cast_id,ballCount]
    _ = _ := by
      apply sum_congr rfl
      intro r hr
      rcases mem_disjSum.mp hr with ⟨v,hv,rfl⟩|⟨u,hu,rfl⟩
      · have h := vote_gain f v (mem_range.mp (mem_product.mp (mem_product.mp hv).1).1)
        unfold voteText at h
        simp only [reward]
        split_ifs at h ⊢ <;> omega
      rcases mem_disjSum.mp hu with ⟨e,he,rfl⟩|⟨i,_,rfl⟩
      · have h := edge_gain f (edge_ok k V G e he)
        unfold edgeText at h
        simp only [reward]
        split_ifs at h ⊢ <;> omega
      change (if edit (k+1) (k+1) (choiceText f) (blank i) < k+1 then 1 else 0) = 0
      simp [blank_gain]

private theorem edit_le_max (l m : ℕ) (x y : Text) : edit l m x y ≤ max l m := by
  have h := along_ok 0 (min l m) (m:=min l m) le_rfl
  have a : aligned l m (along 0 (min l m)) :=
    ⟨h.1.trans (product_subset_product (range_mono (min_le_left ..))
      (range_mono (min_le_right ..))),h.2⟩
  have := edit_le a x y
  have := accounting a x y
  have := along_card 0 (min l m)
  omega

private theorem coverage_saving (l m : ℕ) (x : Text) (S : Finset Row) :
    priced l m x S + ballCount l m x S * (max l m - m + 1) ≤ S.card * max l m := by
  have row (r : Row) (_ : r ∈ S) :
      edit l m x (rowText r) +
        (if edit l m x (rowText r) < m then max l m - m + 1 else 0) ≤ max l m := by
    have := edit_le_max l m x (rowText r)
    split <;> omega
  have h := sum_le_sum row
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at h
  exact h

private theorem coverage_length {k l e b c H : ℕ} (hk : 2 ≤ k) (he : 0 < e)
    (hb : (k+1)*e < b) (hc : c ≤ l) (hits : (k+1)*b ≤ H)
    (cap : H * (max l (k+1) - (k+1) + 1) ≤ l*e + c*b) : l ≤ k+1 := by
  by_contra! bad
  rw [max_eq_left bad.le] at cap
  let d := l - (k+1)
  have hd : 0 < d := Nat.sub_pos_of_lt bad
  have len : l = k+1+d := by omega
  have limit : k*d*b ≤ l*e := by
    apply Nat.le_of_add_le_add_right (b:=l*b)
    calc
      _ = (k+1)*b*(d+1) := by rw [len]; ring
      _ ≤ H*(d+1) := Nat.mul_le_mul_right _ hits
      _ ≤ l*e + c*b := cap
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right b hc) _
  have size : l ≤ (k+1+1)*d := by
    nlinarith [Nat.mul_le_mul_left (k+1) (show 1 ≤ d from hd)]
  have gap : k+1+1 < (k+1)*k := by nlinarith
  apply (not_lt_of_ge limit)
  calc
    l*e ≤ (k+1+1)*d*e := Nat.mul_le_mul_right _ size
    _ < (k+1)*k*d*e := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right gap hd) he
    _ = k*d*((k+1)*e) := by ring
    _ ≤ k*d*b := Nat.mul_le_mul_left _ hb.le

/-- **Theorem C** (`ext:hard`). A successful ordered selection is equivalent to reaching the required number of distance tests. -/
theorem discard_reduction (k : ℕ) (V : Finset ℕ) (G : Edges) (hk : 2 ≤ k)
    (hv : V.Nonempty) :
    picked k V G ↔ ∃ l x, enoughRows k V G ≤ ballCount l (k+1) x (instanceRows k V G) := by
  constructor
  · rintro ⟨f,hf,g⟩
    obtain ⟨v,hv⟩ := hv
    let z := fun i => if i < k then f i else v
    have h : assignment (k+1) V z := by
      intro i _
      unfold z
      split
      · exact hf _ ‹_›
      exact hv
    have e := (reach_all (G:=G) h).mpr fun i j a b => by simp [z,b,a.trans b,g _ _ a b]
    refine ⟨k+1,choiceText z,?_⟩
    rw [choice_count k V G z h,enoughRows]
    exact Nat.add_le_add_left e _
  rintro ⟨l,x,hits⟩
  let E := edgeList k V G
  let b := multiplicity (k+1) E
  let S := instanceRows k V G
  let c := (activeSlots l (k+1) V x).card
  have small : c ≤ l := by
    classical
    have sub : activeSlots l (k+1) V x ⊆ range l := filter_subset ..
    simpa [c] using card_le_card sub
  have saved := coverage_saving l (k+1) x S
  have budget : S.card * max l (k+1) ≤ priced l (k+1) x S + (l*(E.card+1) + c*b) :=
    total_budget l (k+1) V E b (padding (k+1) E) x
  have cap := Nat.le_of_add_le_add_left (saved.trans budget)
  have minimum : (k+1)*b ≤ ballCount l (k+1) x S :=
    (Nat.le_add_right _ (pairsOf k).card).trans hits
  have len := coverage_length hk (Nat.succ_pos E.card) (Nat.lt_succ_self _) small minimum cap
  rw [max_eq_right len,Nat.sub_self,zero_add,mul_one] at saved
  exact (median_reduction k V G hv).mpr ⟨l,x,(Nat.add_le_add_left hits _).trans saved⟩

end EditRadius
