module

public import NetworkNodalBounds.Power
public import NetworkNodalBounds.Rows

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace NetworkNodalBoundsChallenge

attribute [local instance] Network.verticesFinite
variable {n : ℕ} {N M : Network n} {u v w : N.Vertex} {i j : Fin n}
open Network


theorem arrays (n : ℕ) : Fintype.card (Plan n) ≤ arrayCount n := by
  let f : Plan n → Fin n × (Fin n → Fin n) × (Fin n → Fin n → Bool) :=
    fun p => (p.val.root,p.val.born,p.val.feed)
  have hf : Function.Injective f := by
    rintro ⟨⟨a,b,c⟩,_⟩ ⟨⟨d,e,g⟩,_⟩ h
    simp [f] at h
    rcases h with ⟨rfl,rfl,rfl⟩
    rfl
  simpa [Fintype.card_fun,arrayCount,pow_mul] using Fintype.card_le_of_injective f hf

theorem signs (n : ℕ) : Fintype.card (Finset (Pairs n)) = 2^(n*n) := by
  simp [Pairs]

theorem coordinates (n : ℕ) : (places n).card = n*(n-1) := by
  have h : (places n).card = ∑ _ ∈ places n, (1:ℕ) := by simp
  rw [h,places,sum_filter,Fintype.sum_prod_type]
  have e (x : Fin n) : (∑ y : Fin n, if x ≠ y then (1:ℕ) else 0) = n-1 := by
    have f : univ.filter (fun y => x ≠ y) = univ.erase x := by ext y;simp [ne_comm]
    rw [← sum_filter,f];simp [card_erase_of_mem]
  simp only [e];simp

def top (n : ℕ) :=
  univ.sup (fun s : Finset (Pairs n) => supportValue s + supportValue (univ \ s))

theorem moment_ge (hn : 2 ≤ n) : radix n ^ top n ≤ moment n := by
  have := plan_exists hn
  obtain ⟨s,hs,e⟩ := exists_mem_eq_sup univ univ_nonempty
    (fun s : Finset (Pairs n) => supportValue s + supportValue (univ \ s))
  obtain ⟨p,hp,a⟩ := exists_mem_eq_sup univ univ_nonempty (fun p : Plan n => p.side s)
  obtain ⟨q,hq,b⟩ := exists_mem_eq_sup univ univ_nonempty (fun q : Plan n => q.side (univ \ s))
  apply le_trans _ (single_le_sum (f:=fun t : Finset (Pairs n) =>
    partition t * partition (univ \ t)) (fun _ _ => Nat.zero_le _) hs)
  rw [top,e,supportValue,supportValue,a,b,pow_add]
  exact Nat.mul_le_mul
    (single_le_sum (f:=fun t : Plan n => radix n ^ t.side s) (fun _ _ => Nat.zero_le _) hp)
    (single_le_sum (f:=fun t : Plan n => radix n ^ t.side (univ \ s))
      (fun _ _ => Nat.zero_le _) hq)

theorem moment_lt (n : ℕ) : moment n < radix n ^ (top n+1) := by
  have hb : 0 < radix n := by unfold radix;omega
  have hs (s : Finset (Pairs n)) :
      partition s ≤ arrayCount n * radix n ^ supportValue s := by
    have hh := sum_le_sum (s:=univ) (fun (p : Plan n) hp =>
      Nat.pow_le_pow_right hb (le_sup (s:=univ) (f:=fun t : Plan n => t.side s) hp))
    rw [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at hh
    exact hh.trans (Nat.mul_le_mul_right _ (arrays n))
  have h (s : Finset (Pairs n)) : partition s * partition (univ \ s) ≤
      (arrayCount n)^2 * radix n ^ top n := by
    apply (Nat.mul_le_mul (hs _) (hs _)).trans
    rw [mul_mul_mul_comm,← pow_add,← sq]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb (le_sup (s:=univ)
      (f:=fun s : Finset (Pairs n) => supportValue s + supportValue (univ \ s)) (mem_univ s)))
  apply lt_of_le_of_lt (sum_le_sum (s:=univ) (fun s _ => h s))
  rw [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,signs,← mul_assoc,pow_succ' (radix n) (top n)]
  apply Nat.mul_lt_mul_of_pos_right _ (Nat.pow_pos hb)
  unfold radix;omega

theorem arithmetic_diameter (n : ℕ) (hn : 2 ≤ n) :
    IsGreatest {d : ℕ | ∃ N M : Network n, N.IsTCTC ∧ M.IsTCTC ∧ nodal N M = d}
      (arithmeticDiameter n) := by
  rw [arithmeticDiameter,Nat.log_eq_of_pow_le_of_lt_pow (moment_ge hn) (moment_lt n),
    ← coordinates n]
  exact exact_diameter n hn

end NetworkNodalBoundsChallenge
