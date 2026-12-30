module

public import BlobReconstruction.Inputs

@[expose] public noncomputable section

open BlobReconstruction Finset

namespace BlobReconstructionProof
theorem strategy_capacity {C O Q : Type*} [Fintype O] [Nonempty O]
    (t : Strategy C Q O) (s : ℕ) (h : t.within s) :
    ∃ out : Finset C, out.card ≤ (Fintype.card O)^s ∧
      ∀ o : Q → O, t.output o ∈ out := by
  classical
  induction t generalizing s with
  | done c =>
    exact ⟨{c}, by
      rw [card_singleton]
      have : 0 < Fintype.card O := Fintype.card_pos
      exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ this.ne'), fun _ => mem_singleton_self _⟩
  | ask q f ih =>
    cases s with
    | zero => exact False.elim h
    | succ s =>
      choose out hc ho using fun a => ih a s (h a)
      refine ⟨univ.biUnion out, ?_, fun o =>
        mem_biUnion.mpr ⟨o q, mem_univ _, ho _ o⟩⟩
      calc
        _ ≤ ∑ a, (out a).card := card_biUnion_le
        _ ≤ ∑ _a : O, (Fintype.card O)^s := sum_le_sum fun a _ => hc a
        _ = _ := by simp [pow_succ, Nat.mul_comm]

theorem adaptive_lower {C O Q : Type*} [Fintype O] [Nonempty O]
    (t : Strategy C Q O) (s n : ℕ) (h : t.within s) (hn : 3 ≤ n)
    (objects : Finset C) (many : (2*n-5).doubleFactorial ≤ objects.card)
    (exactness : ∀ c ∈ objects, ∃ o : Q → O, t.output o = c) :
    ((n-3)/2)^((n-3)/2) ≤ (Fintype.card O)^s := by
  classical
  obtain ⟨out, hc, ho⟩ := strategy_capacity t s h
  have sub : objects ⊆ out := by
    intro c hmem
    obtain ⟨o, h⟩ := exactness c hmem
    exact h ▸ ho o
  apply le_trans _ (many.trans ((card_le_card sub).trans hc))
  let m := (n-3)/2
  let i := n-3-m
  have hbase : m ≤ 2*i+1 := by dsimp [i, m]; omega
  have aux (j : ℕ) : m ^ j ≤ (2*(i+j)+1).doubleFactorial := by
    induction j with
    | zero =>
      rw [pow_zero]
      exact Nat.doubleFactorial_pos _
    | succ j ih =>
      rw [pow_succ, show 2*(i+(j+1))+1 = 2*(i+j)+1+2 by omega,
        Nat.doubleFactorial_add_two, Nat.mul_comm]
      exact Nat.mul_le_mul (by omega) ih
  have e : 2*n-5 = 2*(i+m)+1 := by dsimp [i,m]; omega
  rw [e]
  exact aux m
end BlobReconstructionProof
