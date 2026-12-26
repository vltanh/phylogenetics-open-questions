module
public import WindowPooling.PackDefs

@[expose] public section
namespace WindowPoolingProof
open WindowPooling Finset

lemma extract_digit {ι : Type*} (s : Finset ι) (w d : ι → ℕ) (B e : ℕ)
    (hb : ∑ i ∈ s, w i < B) :
    (∑ i ∈ s, w i * B^(d i)) / B^e % B = ∑ i ∈ s, if d i = e then w i else 0 := by
  let lo (i : ι) := if d i < e then w i * B^(d i) else 0
  let mid (i : ι) := if d i = e then w i else 0
  let hi (i : ι) := if e < d i then w i * B^(d i-(e+1)) else 0
  have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) hb
  have heq (i : ι) : w i * B^(d i) = lo i + B^e * (mid i + B * hi i) := by
    rcases lt_trichotomy (d i) e with h|h|h
    · simp [lo,mid,hi,h,h.ne,h.not_gt]
    · simp [lo,mid,hi,h,mul_comm]
    · simp only [lo,mid,hi,ite_eq_right h.not_gt,ite_eq_right h.ne',ite_eq_left h,
        zero_add]
      conv_lhs => rw [show d i = (e+1)+(d i-(e+1)) by omega,pow_add,pow_succ]
      ring
  have hm : ∑ i ∈ s, mid i < B := lt_of_le_of_lt
    (sum_le_sum fun i _ => by unfold mid; split <;> omega) hb
  have hl : ∑ i ∈ s, lo i < B^e := by
    cases e with
    | zero => simp [lo]
    | succ e =>
      apply lt_of_le_of_lt _ (show (∑ i ∈ s, w i)*B^e < B^(e+1) by
        rw [pow_succ',Nat.mul_lt_mul_right (by positivity : 0 < B^e)]
        exact hb)
      rw [sum_mul]
      apply sum_le_sum
      intro i _
      unfold lo
      split
      · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB (by omega))
      exact Nat.zero_le _
  simp_rw [heq]
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,← mul_sum,
    Nat.add_mul_div_left _ _ (by positivity : 0 < B^e),Nat.div_eq_of_lt hl,zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hm]

lemma tiePoly_expansion (B K N : ℕ) (hB : 2 ≤ B) (hK : 0 < K) :
    tiePoly B K N = ∑ u ∈ range (N+1), ∑ v ∈ range (N+1), tieUnits u v * B^(u+K*v) := by
  have hb' : 2 ≤ B^K := hB.trans (le_self_pow₀ (by omega) (by omega))
  rw [sum_range_succ']
  simp_rw [sum_range_succ' (n := N)]
  simp only [tieUnits,Nat.succ_ne_zero,ite_false,ite_true,zero_add,mul_zero,pow_zero,mul_one,
    add_zero,pow_add,pow_mul]
  simp only [sum_add_distrib,← mul_assoc,← mul_sum,← sum_mul]
  simp only [Nat.geomSum_eq hB,Nat.geomSum_eq hb']
  unfold tiePoly positivePowers
  ring

end WindowPoolingProof
