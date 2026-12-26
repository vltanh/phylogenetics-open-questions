module
public import Alloc.Intervals
@[expose] public noncomputable section
namespace Alloc
open Finset

theorem exchange {K : Type} [Fintype K] [DecidableEq K] (q : ℕ)
    (gap : ℕ → ℕ → Equiv.Perm K → ℝ)
    (fixed : ∀ i j, i < j → j ≤ q → gap i j (Equiv.refl K) = 0)
    (splice : ∀ i j l, i < j → j < l → l ≤ q → ∀ f g : Equiv.Perm K,
      gap i l (f.trans g) ≤ gap i j f + gap j l g)
    (bad : ∀ i, i < q → ∃ f, gap i (i+1) f < 0) :
    q < Nat.factorial (Fintype.card K) := by
  classical
  have alt (i : ℕ) : ∃ f, i < q → gap i (i+1) f < 0 := by
    by_cases h : i < q
    · obtain ⟨f,hf⟩ := bad i h
      exact ⟨f,fun _ => hf⟩
    · exact ⟨Equiv.refl K,fun h' => False.elim (h h')⟩
  choose f hf using alt
  let P : ℕ → Equiv.Perm K := Nat.rec (Equiv.refl K) (fun i e => e.trans (f i))
  have step (j : ℕ) : P (j+1) = (P j).trans (f j) := rfl
  have improves (i j : ℕ) (ij : i < j) (up : j ≤ q) :
      gap i j ((P i).symm.trans (P j)) < 0 := by
    induction j,ij using Nat.le_induction with
    | base =>
      have eq : (P i).symm.trans (P (i+1)) = f i := by
        ext z
        simp [step]
      rw [eq]
      exact hf i up
    | succ j lt ih =>
      have eq : (P i).symm.trans (P (j+1)) = ((P i).symm.trans (P j)).trans (f j) := rfl
      rw [eq]
      exact lt_of_le_of_lt (splice i j (j+1) lt (by omega) up _ _)
        (add_neg (ih (by omega)) (hf j up))
  have ne (i j : ℕ) (ij : i < j) (up : j ≤ q) (e : P i = P j) : False := by
    have h := improves i j ij up
    rw [e,Equiv.symm_trans_self,fixed i j ij up] at h
    exact lt_irrefl _ h
  have inj : Function.Injective (fun i : Fin (q+1) => P i.val) := by
    intro i j eq
    apply Fin.ext
    exact le_antisymm (le_of_not_gt (fun h => ne _ _ h (by omega) eq.symm))
      (le_of_not_gt (fun h => ne _ _ h (by omega) eq))
  have card := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fin,Fintype.card_perm] at card
  exact card

theorem concentrate (weight : ℕ → ℕ → ℕ) (n a b j : ℕ) (ab : a ≤ b) (bn : b ≤ n)
    (add : ∀ u v z, u ≤ v → v ≤ z → z ≤ n → weight u v + weight v z ≤ weight u z)
    (cap : weight 0 n ≤ j) (full : j ≤ weight a b) : weight 0 a = 0 ∧ weight b n = 0 := by
  have h := add 0 a b (Nat.zero_le _) ab bn
  have h' := add 0 b n (Nat.zero_le _) bn le_rfl
  omega

theorem charged {I J : Type} [DecidableEq J] (s : Finset I) (pay : I → Finset J)
    (cover : Finset J) (m : ℕ) (sub : ∀ i ∈ s, pay i ⊆ cover)
    (freq : ∀ j ∈ cover, (s.filter (fun i => j ∈ pay i)).card ≤ m) :
    ∑ i ∈ s, (pay i).card ≤ cover.card * m := by
  calc
    _ = ∑ i ∈ s, ∑ j ∈ cover, if j ∈ pay i then (1 : ℕ) else 0 := by
      apply sum_congr rfl
      intro i hi
      rw [← sum_filter]
      have eq : cover.filter (fun j => j ∈ pay i) = pay i := by
        ext z
        simp only [mem_filter,and_iff_right_iff_imp]
        exact fun h => sub i hi h
      simp [eq]
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_card_nsmul _ _ _
      intro j hj
      rw [← sum_filter]
      simpa using freq j hj

end Alloc
