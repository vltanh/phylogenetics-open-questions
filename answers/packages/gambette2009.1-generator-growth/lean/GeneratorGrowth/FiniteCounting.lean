module

public import GeneratorGrowth.Defs

@[expose] public section
noncomputable section

namespace GeneratorGrowth
attribute [local instance] Classical.propDecidable
open Finset

theorem card_eq_of_fintypes {A : Type*} (left right : Fintype A) :
    @Fintype.card A left = @Fintype.card A right :=
  @Fintype.card_congr A A left right (Equiv.refl A)

theorem card_le_mul_fibres {A B : Type*} [Fintype A] [Fintype B]
    (f : A → B) (m : ℕ) (h : ∀ b, Fintype.card {a // f a = b} ≤ m) :
    Fintype.card A ≤ Fintype.card B * m := by
  classical
  calc
    Fintype.card A = ∑ b, Fintype.card {a // f a = b} := by
      simpa only [Fintype.card_sigma] using
        (Fintype.card_congr (Equiv.sigmaFiberEquiv f)).symm
    _ ≤ ∑ _b : B, m := sum_le_sum (fun b _ => h b)
    _ = Fintype.card B * m := by simp

theorem card_equivalences {A B : Type*} [Fintype A] [Fintype B]
    (e : A ≃ B) : Fintype.card (A ≃ B) = (Fintype.card A).factorial := by
  classical
  let E : (A ≃ B) ≃ Equiv.Perm A := {
    toFun := fun f => f.trans e.symm
    invFun := fun f => f.trans e
    left_inv := by intro f; ext a; simp
    right_inv := by intro f; ext a; simp }
  rw [Fintype.card_congr E]
  simpa only [Nat.card_eq_fintype_card] using (Nat.card_perm (α := A))

/-- Every assignment with prescribed fibre sizes comes from a genuine port bijection. -/
theorem assignment_realization {A B : Type*} [Fintype A] [Fintype B]
    (capacity : B → ℕ) (f : A → B)
    (h : ∀ b, Fintype.card {a // f a = b} = capacity b) :
    ∃ E : A ≃ ((b : B) × Fin (capacity b)), ∀ a, (E a).1 = f a := by
  classical
  let E := (Equiv.sigmaFiberEquiv f).symm.trans
    (Equiv.sigmaCongrRight (fun b => Fintype.equivFinOfCardEq (h b)))
  exact ⟨E, fun _ => rfl⟩

theorem assignment_count {A B : Type*} [Fintype A] [Fintype B]
    (capacity : B → ℕ) :
    Fintype.card (Assignments (A := A) capacity) ≤ (Fintype.card A).factorial := by
  classical
  let T := (b : B) × Fin (capacity b)
  let code : Assignments (A := A) capacity → (A ≃ T) :=
    fun f => Classical.choose (assignment_realization capacity f.1 f.2)
  have hc : ∀ f a, (code f a).1 = f.1 a :=
    fun f => Classical.choose_spec (assignment_realization capacity f.1 f.2)
  have hi : Function.Injective code := by
    intro f g he
    apply Subtype.ext
    funext a
    exact (hc f a).symm.trans ((congrArg (fun E : A ≃ T => (E a).1) he).trans (hc g a))
  by_cases hn : Nonempty (Assignments (A := A) capacity)
  · obtain ⟨f⟩ := hn
    calc
      Fintype.card (Assignments (A := A) capacity) ≤ Fintype.card (A ≃ T) :=
        Fintype.card_le_of_injective code hi
      _ = (Fintype.card A).factorial := by
        rw [← Nat.card_eq_fintype_card]
        rw [Nat.card_congr (by
          let e := code f
          exact (Equiv.equivCongr (Equiv.refl A) e.symm))]
        rw [Nat.card_perm (α := A), Nat.card_eq_fintype_card]
  · let : IsEmpty (Assignments (A := A) capacity) := ⟨fun f => hn ⟨f⟩⟩
    simp

theorem factorial_tail_bound (n k M : ℕ) (hM : n + k ≤ M) :
    (n + k).factorial ≤ n.factorial * M ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev : n + k ≤ M := by omega
    have hl : n + k + 1 ≤ M := by omega
    rw [show n + (k + 1) = (n + k) + 1 by omega, Nat.factorial_succ, pow_succ]
    calc
      (n + k + 1) * (n + k).factorial ≤ M * (n.factorial * M ^ k) :=
        Nat.mul_le_mul hl (ih hprev)
      _ = n.factorial * (M ^ k * M) := by ring

end GeneratorGrowth
