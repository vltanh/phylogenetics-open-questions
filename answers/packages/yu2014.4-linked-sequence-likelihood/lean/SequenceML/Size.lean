module

public import SequenceML.Columns

set_option autoImplicit false

@[expose] public section

namespace SequenceML
noncomputable section
open Finset
open scoped Classical

variable {n s v : ℕ} {P : Type}


lemma support_witness (x : Alignment n s) (m : Mode n) (h : m ∈ (profiles x).support) :
    ∃ r : Alignment n s, profile r = m ∧ ∑ i, r i = 0 := by
  rw [MvPolynomial.mem_support_iff,Proof.column_product] at h
  obtain ⟨r,_,k⟩ := exists_ne_zero_of_sum_ne_zero h
  refine ⟨r,?_,?_⟩
  · by_contra e; simp [e] at k
  · by_contra e; simp [linearWeight,e] at k

lemma degree_size (r : Alignment n s) (b : Block n) : degree r b ≤ s := by
  have h : ∀ j, (if freq r b j = 0 then 0 else 1 : ℕ) ≤ 1 := by intro j;split <;> omega
  simpa [degree,mismatch] using sum_le_sum (s := univ) (fun j _ => h j)

lemma degree_zero (r : Alignment n s) : degree r 0 = 0 := by simp [degree,freq,mismatch]

lemma complement (r : Alignment n s) (h : ∑ i, r i = 0) (b : Block n) :
    degree r (1-b) = degree r b := by
  have k : freq r (1-b) = -freq r b := by simp [freq,sub_smul,sum_sub_distrib,h]
  simp [degree,k,mismatch]

def unpack (b : Block n) : Block (n+1) := Fin.cons (0:Bit) b

lemma trigger (b : Block (n+1)) (h : b 0 = 0) : unpack (Fin.tail b) = b := by
  unfold unpack
  nth_rw 1 [← h]
  exact Fin.cons_self_tail b

lemma unpack_zero : unpack (0 : Block n) = 0 := by
  funext i
  cases i using Fin.cases <;> simp [unpack]

def record (x : Alignment (n+1) s) (M : ↥(profiles x).support) :
    Channel n → Fin (s+1) := fun b => ⟨M.val (unpack b.val),by
      obtain ⟨r,k,_⟩ := support_witness _ _ M.property
      rw [← k,profile_apply]
      exact Nat.lt_succ_of_le (degree_size _ _)⟩

lemma channel_count (n : ℕ) : Fintype.card (Channel n) = 2^n - 1 := by
  unfold Channel
  change Fintype.card {b : Block n // ¬ b = 0} = _
  rw [Fintype.card_subtype_compl]
  simp [Block,Bit,ZMod.card]

lemma record_inj (x : Alignment (n+1) s) : Function.Injective (record x) := by
  intro M T e
  obtain ⟨r,k,l⟩ := support_witness _ _ M.property
  obtain ⟨q,u,v⟩ := support_witness _ _ T.property
  have g (a : Block (n+1)) (b : a 0 = 0) : degree r a = degree q a := by
    rw [←trigger _ b]
    by_cases f : Fin.tail a = 0
    · rw [f,unpack_zero,degree_zero,degree_zero]
    have h := congrArg Fin.val (congrFun e ⟨Fin.tail a,f⟩)
    change M.val (unpack (Fin.tail a)) = T.val (unpack (Fin.tail a)) at h
    rw [←k,←u] at h
    exact h
  apply Subtype.ext
  ext a
  rw [←k,←u,profile_apply,profile_apply]
  have h : ∀ b : Bit, b = 0 ∨ b = 1 := by decide +kernel
  rcases h (a 0) with h|h
  · exact g a h
  rw [←complement r l a,←complement q v a]
  exact g _ (by simp [h])

/-- `thm:count` Complement symmetry bounds the surviving profiles polynomially in locus length for fixed sample size. -/
theorem Proof.profile_bound {n s : ℕ} (x : Alignment (n+1) s) :
    (profiles x).support.card ≤ (s+1)^(2^n-1) := by
  have h := Fintype.card_le_of_injective (record x) (record_inj x)
  rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,channel_count] at h
  exact h

end
end SequenceML
