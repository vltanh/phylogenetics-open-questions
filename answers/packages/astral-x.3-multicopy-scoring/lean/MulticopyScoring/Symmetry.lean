module

public import MulticopyScoring.Classes

@[expose] public section

noncomputable section
open Finset MulticopyScoringDraft

namespace MulticopyScoring

private theorem balance_swap (a b : Row) :
    (∑ p ∈ Assignments.filter (fun p => p.2.1 < p.2.2),
        (a p.1).choose 2 * b p.2.1 * b p.2.2) * 2 =
      ∑ p ∈ Assignments, (a p.1).choose 2 * b p.2.1 * b p.2.2 := by
  rw [mul_two, ← sum_filter_add_sum_filter_not Assignments (fun p => p.2.1 < p.2.2)]
  congr 1
  refine sum_bij' (fun p _ => (p.1, p.2.2, p.2.1)) (fun p _ => (p.1, p.2.2, p.2.1)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp [Assignments] at hp ⊢
    exact ⟨⟨hp.1.2.1, hp.1.1, (Ne.symm hp.1.2.2)⟩, hp.2.le⟩
  · intro p hp
    simp [Assignments] at hp ⊢
    exact ⟨⟨hp.1.2.1, hp.1.1, (Ne.symm hp.1.2.2)⟩, lt_of_le_of_ne hp.2 (Ne.symm hp.1.2.2)⟩
  · intro _ _; rfl
  · intro _ _; rfl
  · intro _ _; ring

private theorem pair_swap (a b c : Row) :
    (∑ p ∈ Assignments, (b p.1).choose 2 * a p.2.1 * c p.2.2) =
      ∑ p ∈ Assignments, (b p.2.1).choose 2 * a p.1 * c p.2.2 := by
  refine sum_bij' (fun p _ => (p.2.1,p.1,p.2.2)) (fun p _ => (p.2.1,p.1,p.2.2)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp [Assignments] at hp ⊢
    exact ⟨(Ne.symm hp.1), hp.2.2, hp.2.1⟩
  · intro p hp
    simp [Assignments] at hp ⊢
    exact ⟨(Ne.symm hp.1), hp.2.2, hp.2.1⟩
  · intro _ _; rfl
  · intro _ _; rfl
  · intro _ _; rfl

/-- `lem:double` The doubled local score is the sum over ordered colors. -/
theorem doubled_weight (a b c : Row) :
    LocalWeight a b c * 2 = ∑ p ∈ Assignments,
      ((a p.1).choose 2 * b p.2.1 * b p.2.2 +
       a p.1 * b p.2.1 * c p.2.2 * (a p.1 + b p.2.1 - 2)) := by
  unfold LocalWeight
  rw [add_mul, balance_swap, sum_add_distrib]
  congr 1
  simp only [add_mul, sum_add_distrib]
  rw [pair_swap a b c, sum_mul, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  rw [← add_mul, ← add_mul, unbalanced_weight_equivalence]

/-- `prop:symmetry` The local weight is unchanged by any color permutation. -/
theorem permute_weight (a b c : Row) (e : Equiv.Perm (Fin 3)) :
    LocalWeight (a ∘ e) (b ∘ e) (c ∘ e) = LocalWeight a b c := by
  apply Nat.mul_right_cancel (by decide : 0 < 2)
  rw [doubled_weight, doubled_weight]
  refine sum_bij' (fun p _ => (e p.1, e p.2.1, e p.2.2))
    (fun p _ => (e.symm p.1, e.symm p.2.1, e.symm p.2.2)) ?_ ?_ ?_ ?_ ?_
  · intro p hp; simpa [Assignments] using hp
  · intro p hp; simpa [Assignments] using hp
  · intro p _; simp
  · intro p _; simp
  · intro _ _; rfl

theorem exact_relabel {S : Type*} [DecidableEq S] (t : Family S) (c : Paint S)
    (E : Finset S) (e : Equiv.Perm (Fin 3)) :
    explicitScore (e ∘ c) t E = explicitScore c t E := by
  have h (A : Finset S) : ColorCount A (e ∘ c) = ColorCount A c ∘ e.symm := by
    funext i
    simp [ColorCount, Equiv.eq_symm_apply]
  induction t generalizing E with
  | leaf s => rfl
  | node flag l r hl hr =>
      rw [explicitScore, explicitScore, local_classes, local_classes, h, h, h,
        permute_weight, hl, hr]

/-- `prop:symmetry` The full packed weight permits canonical ordering of a candidate. -/
theorem permute_forest {S : Type*} [DecidableEq S] (forest : List (Family S))
    (hf : ∀ t ∈ forest, valid t) (c : Paint S) (e : Equiv.Perm (Fin 3)) :
    packedWeight forest (e ∘ c) = packedWeight forest c := by
  rw [forest_exact _ hf, forest_exact _ hf, exactWeight, exactWeight]
  simp_rw [exact_relabel]

end MulticopyScoring
