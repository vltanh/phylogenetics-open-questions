module

public import PairedMarkers.BlockDefs

public section
noncomputable section
namespace PairedMarkers.Proof
open Finset

variable {K S : Type} [Fintype K] [DecidableEq K] {n : ℕ}

theorem available_pair (M : Model S K) (seen : S → Bool) (x : Box K n)
    (allowed : Allowed M seen x) (nt : ¬Stop M seen x) :
    ∃ s a b, M.carry a s = true ∧ M.carry b s = true ∧
      0 < multisetOf x a ∧ 0 < multisetOf x b ∧ (a=b → 2 ≤ multisetOf x a) := by
  classical
  unfold Stop at nt
  push Not at nt
  obtain ⟨s,hs⟩ := nt
  have ha := allowed s
  let f := fun k => if M.carry k s then multisetOf x k else 0
  have hi : 2 ≤ ∑ k, f k := by
    change 2 ≤ loadAt M (multisetOf x) s
    split at hs <;> rename_i e <;> simp [e] at ha <;> omega
  have ex : ∃ a, 0 < f a := by
    by_contra! hn
    have he : ∑ k, f k ≤ 0 := sum_nonpos (fun i _ => hn i)
    omega
  have get (a) (h : 0 < f a) : M.carry a s = true ∧ 0 < multisetOf x a := by
    unfold f at h
    split at h
    · exact ⟨by assumption,h⟩
    omega
  obtain ⟨a,pa⟩ := ex
  obtain ⟨cas,ax⟩ := get a pa
  by_cases two : 2 ≤ multisetOf x a
  · exact ⟨s,a,a,cas,cas,ax,ax,fun _ => two⟩
  have exb : ∃ b, b ≠ a ∧ 0 < f b := by
    by_contra! hn
    rw [sum_eq_single_of_mem a (mem_univ _) (fun b _ ne => Nat.eq_zero_of_le_zero (hn b ne))] at hi
    exact two (by simpa [f,cas] using hi)
  obtain ⟨b,ba,pb⟩ := exb
  obtain ⟨cbs,bx⟩ := get b pb
  exact ⟨s,a,b,cas,cbs,ax,bx,fun eq => False.elim (ba eq.symm)⟩

omit [Fintype K] in
private theorem hist_pair (a b i : K) :
    hist [a,b] i = (if i=a then 1 else 0) + (if i=b then 1 else 0) := by
  have one (x : K) (l : List K) :
      hist (x::l) i = (if i=x then 1 else 0) + hist l i := by
    by_cases e : i=x
    · subst i
      simp [hist,add_comm]
    simp [hist,e,Ne.symm e]
  rw [one,one]
  simp [hist]

private theorem shifted_sum (x y : K → ℕ) (a b d : K)
    (h : update x y [a,b] [d]) (p : K → ℕ) :
    (∑ k, y k * p k) + (p a + p b) = (∑ k, x k * p k) + p d := by
  have z : ∑ k, hist [a,b] k * p k = p a + p b := by
    simp [hist_pair,add_mul,ite_mul,sum_add_distrib]
  have q : ∑ k, hist [d] k * p k = p d := by
    have eq (k) : hist [d] k = if k=d then 1 else 0 := by
      by_cases hd : k=d
      · simp [hist,hd]
      simp [hist,hd,Ne.symm hd]
    simp [eq,ite_mul]
  calc
    _ = (∑ k, y k * p k) + ∑ k, hist [a,b] k * p k := by rw [z]
    _ = (∑ k, x k * p k) + ∑ k, hist [d] k * p k := by
      simp only [← sum_add_distrib,← add_mul]
      exact sum_congr rfl (fun k _ => congrArg (· * p k) (h k))
    _ = _ := by rw [q]

theorem merger_target (M : Model S K) (hM : M.Valid) (seen : S → Bool) (x : Box K n)
    (allowed : Allowed M seen x) (a b d : K) (has : ∃ s, M.carry d s = true)
    (pa : 0 < multisetOf x a) (pb : 0 < multisetOf x b)
    (pab : a=b → 2 ≤ multisetOf x a) (hd : M.combine a b = some d) :
    ∃ y : Box K n, Allowed M seen y ∧ update (multisetOf x) (multisetOf y) [a,b] [d] ∧
      (∑ k, multisetOf y k) + 1 = ∑ k, multisetOf x k := by
  let z := fun k => multisetOf x k + hist [d] k - hist [a,b] k
  have eq : update (multisetOf x) z [a,b] [d] := by
    intro i
    apply Nat.sub_add_cancel
    rw [hist_pair]
    split_ifs with ha hb
    · have := pab (ha.symm.trans hb)
      rw [← ha] at this
      omega
    · rw [← ha] at pa
      omega
    · rename_i hb
      rw [← hb] at pb
      omega
    · omega
  have site (t) : loadAt M z t + (if M.carry a t && M.carry b t then 1 else 0) =
      loadAt M (multisetOf x) t := by
    have h := shifted_sum _ _ _ _ _ eq (fun k => if M.carry k t then 1 else 0)
    have comb := hM.2.2.2.1 a b d hd t
    unfold loadAt
    simp only [mul_ite,mul_one,mul_zero,comb] at h
    cases ha : M.carry a t <;> cases hb : M.carry b t <;> simp [ha,hb] at h ⊢ <;> omega
  have val (t) (k) (hk : M.carry k t = true) : multisetOf x k ≤ loadAt M (multisetOf x) t := by
    unfold loadAt
    simpa [hk] using single_le_sum
      (f := fun j => if M.carry j t then multisetOf x j else 0)
      (fun i _ => Nat.zero_le _) (mem_univ k)
  have ok (t) : if seen t then 1 ≤ loadAt M z t ∧ loadAt M z t ≤ n
                  else loadAt M z t = 0 := by
    have ht := allowed t
    have h := site t
    by_cases e : seen t = true
    · simp only [e,ite_true] at ht ⊢
      split at h
      · rename_i yes
        obtain ⟨ha,hb⟩ := Bool.and_eq_true _ _ |>.mp yes
        have low : multisetOf x a + multisetOf x b ≤ loadAt M (multisetOf x) t ∨
            2 ≤ loadAt M (multisetOf x) t := by
          by_cases eq : a=b
          · exact Or.inr ((pab eq).trans (val t a ha))
          left
          have sub := sum_le_sum_of_subset (f := fun j => if M.carry j t then multisetOf x j else 0)
            (subset_univ ({a,b} : Finset K))
          simpa [loadAt,eq,ha,hb] using sub
        omega
      omega
    simp [e] at ht ⊢
    omega
  have bound (i) : z i < n+1 := by
    by_cases hi : i=d
    · subst i
      obtain ⟨s,cd⟩ := has
      have v : z d ≤ loadAt M z s := by
        unfold loadAt
        simpa [cd] using single_le_sum (f := fun j => if M.carry j s then z j else 0)
          (fun i _ => Nat.zero_le _) (mem_univ d)
      have h := ok s
      split at h <;> omega
    have zero : hist [d] i = 0 := by simp [hist,Ne.symm hi]
    have hi := eq i
    have lt : multisetOf x i < n+1 := (x i).isLt
    omega
  refine ⟨fun i => ⟨z i,bound i⟩,ok,eq,?_⟩
  have tot := shifted_sum _ _ _ _ _ eq (fun _ => 1)
  simp only [mul_one] at tot
  change (∑ k, z k) + 1 = ∑ k, multisetOf x k
  omega

end PairedMarkers.Proof
