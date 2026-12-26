module
public import ProjectedWavefront.Transitions
@[expose] public section
noncomputable section
namespace ProjectedWavefront

def occupation (b : Fin k → Bool) : Nat := ∑ i, if b i then 1 else 0
def separations (b : Fin k → Bool) : Nat :=
  ∑ i, ∑ j, if i < j ∧ b i ≠ b j then 1 else 0
lemma occupation_le (b : Fin k → Bool) : occupation b ≤ k := by
  calc
    occupation b ≤ ∑ _ : Fin k, 1 := Finset.sum_le_sum (fun i _ => by split_ifs <;> omega)
    _ = k := by simp
lemma occupation_false (b : Fin k → Bool) :
    (∑ i : Fin k, if b i then 0 else 1) = k-occupation b := by
  have h : occupation b + (∑ i : Fin k, if b i then 0 else 1) = k := by
    rw [occupation,← Finset.sum_add_distrib]
    simp only [show (fun i => (if b i then 1 else 0) + (if b i then 0 else 1)) = (fun _ => 1) by
      funext i; cases b i <;> rfl]
    simp
  omega
lemma separation_count (b : Fin k → Bool) :
    separations b = occupation b * (k-occupation b) := by
  induction k with
  | zero => simp [separations,occupation]
  | succ k ih =>
    let b' : Fin k → Bool := fun i => b i.succ
    have hs : separations b = (∑ j : Fin k, if b 0 ≠ b' j then 1 else 0) + separations b' := by
      simp only [separations,Fin.sum_univ_succ]
      simp [b',Fin.succ_lt_succ_iff]
    have ho : occupation b = (if b 0 then 1 else 0) + occupation b' := by
      unfold occupation
      rw [Fin.sum_univ_succ]
    rw [hs,ho,ih b']
    have hm := occupation_le b'
    cases hb : b 0 with
    | false =>
      have he : (∑ j : Fin k, if false ≠ b' j then 1 else 0) = occupation b' := by
        apply Finset.sum_congr rfl
        intro j _
        cases b' j <;> rfl
      simp only [Bool.false_eq_true,↓reduceIte,Nat.zero_add,he]
      have hn : k+1-occupation b' = (k-occupation b')+1 := by omega
      rw [hn]
      simp [Nat.mul_add,Nat.add_comm]
    | true =>
      have he : (∑ j : Fin k, if true ≠ b' j then 1 else 0) = k-occupation b' := by
        rw [← occupation_false b']
        apply Finset.sum_congr rfl
        intro j _
        cases b' j <;> rfl
      simp only [↓reduceIte,he]
      have hn : k+1-(1+occupation b') = k-occupation b' := by omega
      rw [hn]
      simp [Nat.add_mul]

lemma occupation_pos (b : Fin k → Bool) (h : ∃ i, b i = true) : 0 < occupation b := by
  obtain ⟨i,hi⟩ := h
  have hh : 1 ≤ occupation b := by
    change 1 ≤ ∑ j : Fin k, if b j then 1 else 0
    simpa only [hi,↓reduceIte] using
      (Finset.single_le_sum (f := fun j : Fin k => if b j then 1 else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  omega
lemma occupation_lt (b : Fin k → Bool) (h : ∃ i, b i = false) : occupation b < k := by
  have hp := occupation_pos (fun i => !(b i)) (by obtain ⟨i,hi⟩ := h; exact ⟨i,by simp [hi]⟩)
  have he : occupation (fun i => !(b i)) = k-occupation b := by
    rw [← occupation_false b]
    unfold occupation
    apply Finset.sum_congr rfl
    intro i _
    change (if !(b i) then 1 else 0) = (if b i then 0 else 1)
    cases hbi : b i <;> simp
  omega

end ProjectedWavefront
