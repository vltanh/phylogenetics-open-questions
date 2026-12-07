module
public import CPExtrema.Ranks
public noncomputable section
namespace CPExtrema

private theorem bits_bit (n : ℕ) (hn : 1 ≤ n) (b : Bool) :
    bits (Nat.bit b n) = bits n ++ [b] := by
  have hbound := (Nat.log2_eq_iff (n:=n) (by omega : n ≠ 0)).mp rfl
  have hlog : (Nat.bit b n).log2 = n.log2+1 := by
    apply (Nat.log2_eq_iff (n:=Nat.bit b n) (Nat.bit_ne_zero b (by omega))).mpr
    rw [pow_succ (2:ℕ) n.log2, pow_succ (2:ℕ) (n.log2+1)]
    cases b <;> simp [Nat.bit_false_apply,Nat.bit_true_apply,pow_succ] <;> omega
  unfold bits
  rw [hlog, List.range_succ_eq_map, List.reverse_cons, ← List.map_reverse, List.map_append]
  simp [Nat.testBit_succ,Nat.bit_div_two]

private theorem two_inverse (m : ℕ) (ho : Odd m) :
    2*((m+1)/2) ≡ 1 [MOD m] := by
  obtain ⟨r,hr⟩ := ho
  have h : 2*((m+1)/2)=m+1 := by omega
  change (2*((m+1)/2))%m = 1%m
  rw [h, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod]

private theorem twice_choose_succ (n : ℕ) : n^2+n = (n+1).choose 2 * 2 := by
  have h := Nat.add_one_mul_choose_eq n 1
  rw [Nat.choose_one_right] at h
  calc
    _ = (n+1)*n := by ring
    _ = _ := h

private theorem half_square_mod {m u v : ℕ} (ho : Odd m) (huv : u ≡ v [MOD m]) :
    (u^2+u)*((m+1)/2) ≡ (v+1).choose 2 [MOD m] := by
  have hprod := ((huv.pow 2).add huv).mul (Nat.ModEq.refl ((m+1)/2))
  refine hprod.trans ?_
  rw [twice_choose_succ,mul_assoc]
  simpa using (Nat.ModEq.refl ((v+1).choose 2)).mul (two_inverse m ho)

private theorem half_even_mod {m u v : ℕ} (ho : Odd m) (huv : u ≡ v [MOD m]) :
    (u^2+3*u+2)*((m+1)/2) ≡ (v+2).choose 2 [MOD m] := by
  convert half_square_mod ho (huv.add_right 1) using 1
  ring

private def rankState (n : ℕ) := (low n - 1, low (n+1) - 1)

private theorem low_pos (n : ℕ) (hn : 1 ≤ n) : 1 ≤ low n := by
  by_cases h : n = 1
  · norm_num [h,low,support,Tree.rank,allTrees]
  · exact (show 1 ≤ 2 by decide).trans (ranks_ge_two n (by omega)).1

private theorem rankState_bit (n : ℕ) (hn : 1 ≤ n) (b : Bool) :
    rankState (Nat.bit b n) = if b then
      (((rankState n).2+1).choose 2 + (rankState n).1 + 1,
        ((rankState n).2+2).choose 2)
    else
      (((rankState n).1+2).choose 2,
        ((rankState n).2+1).choose 2 + (rankState n).1 + 1) := by
  have h₁ := low_pos n hn
  have h₂ := low_pos (n+1) (by omega)
  have hc (a : ℕ) : (a+1).choose 2 = a.choose 2 + a := by
    rw [show 2 = 1+1 by decide, Nat.choose_succ_succ', Nat.choose_one_right, add_comm]
  have hchoose₁ : (low n-1+2).choose 2 = (low n).choose 2 + low n := by
    rw [show low n-1+2 = low n+1 by omega, hc]
  have hchoose₂ : (low (n+1)-1+2).choose 2 = (low (n+1)).choose 2 + low (n+1) := by
    rw [show low (n+1)-1+2 = low (n+1)+1 by omega, hc]
  rw [rankState]
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.bit_false_apply, rankState,
      (low_recurrence n hn).1, (low_recurrence n hn).2, hchoose₁,
      show low (n+1)-1+1 = low (n+1) by omega]
    congr 1; omega
  | true =>
    simp only [↓reduceIte, Nat.bit_true_apply, rankState,
      (low_recurrence n hn).2, show 2*n+1+1 = 2*(n+1) by omega,
      (low_recurrence (n+1) (by omega)).1, hchoose₂,
      show low (n+1)-1+1 = low (n+1) by omega]
    congr 1; omega

private theorem residue_transition {m n : ℕ} (ho : Odd m) (hn : 1 ≤ n)
    (s : ℕ×ℕ) (h₁ : s.1 ≡ (rankState n).1 [MOD m])
    (h₂ : s.2 ≡ (rankState n).2 [MOD m]) (b : Bool) :
    residueStep m s b =
      ((rankState (Nat.bit b n)).1%m, (rankState (Nat.bit b n)).2%m) := by
  have hf := half_even_mod ho h₁
  have hg := half_even_mod ho h₂
  have hmid := ((half_square_mod ho h₂).add h₁).add_right 1
  rw [rankState_bit n hn b]
  cases b
  · exact Prod.ext hf hmid
  · exact Prod.ext hmid hg

private theorem residues_state (m n : ℕ) (hm : 3 ≤ m) (ho : Odd m) (hn : 1 ≤ n) :
    residues n m = ((rankState n).1%m, (rankState n).2%m) := by
  induction n using Nat.binaryRec with
  | zero => omega
  | bit b n ih =>
    by_cases h : n=0
    · subst n
      cases b
      · simp [Nat.bit_false_apply] at hn
      · have h0 : low 1 = 1 := by simp [low,support,allTrees,Tree.rank]
        have hr : low 2 = 2 := by
          have h := (low_recurrence 1 (by decide)).1
          rw [h0] at h
          exact h
        have hb : bits 1 = [] := by decide
        rw [show Nat.bit true 0 = 1 by decide, residues, hb]
        simp [rankState, h0,hr,Nat.mod_eq_of_lt (show 1 < m by omega)]
    · have hn' : 1 ≤ n := by omega
      have hprev := ih hn'
      change (bits (Nat.bit b n)).foldl (residueStep m) (0,1) = _
      rw [bits_bit n hn' b, List.foldl_append]
      change residueStep m (residues n m) b = _
      apply residue_transition ho hn'
      · rw [hprev]
        exact Nat.mod_modEq _ _
      · rw [hprev]
        exact Nat.mod_modEq _ _

/-- Reading the low-rank digits maintains the two adjacent rank residues. -/
theorem modularState (m n : ℕ) (hm : 3 ≤ m) (ho : Odd m) (hn : 1 ≤ n) :
    (residues n m).1 < m ∧ (residues n m).2 < m ∧
      ((residues n m).1+1)%m=low n%m ∧ ((residues n m).2+1)%m=low (n+1)%m := by
  rw [residues_state m n hm ho hn]
  refine ⟨Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), ?_, ?_⟩
  · have h := (Nat.mod_modEq (low n-1) m).add_right 1
    change ((low n-1)%m+1)%m=(low n-1+1)%m at h
    rwa [Nat.sub_add_cancel (low_pos n hn)] at h
  · have h := (Nat.mod_modEq (low (n+1)-1) m).add_right 1
    change ((low (n+1)-1)%m+1)%m=(low (n+1)-1+1)%m at h
    rwa [Nat.sub_add_cancel (low_pos (n+1) (by omega))] at h

end CPExtrema
