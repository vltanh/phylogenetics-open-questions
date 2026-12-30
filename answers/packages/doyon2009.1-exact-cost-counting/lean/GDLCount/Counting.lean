module

public import GDLCount.Model

@[expose] public section

namespace GDLCount.Tree

variable {C R : Type*} [Fintype C] [CommSemiring R]

noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- A partition of a weighted finite family by its root value. -/
theorem partition_by_root {A : Type*} [Fintype A]
    (root : A → C) (w : A → R) (f : C → R) :
    (∑ c, f c * ∑ a, if root a = c then w a else 0) =
      ∑ a, f (root a) * w a := by
  classical
  simp_rw [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp

noncomputable def localSum (allowed : Tree → C → Prop) (rel : C → C → Prop)
    (v : Tree → C → R) (e : C → C → R) (t : Tree) (c : C) : R := by
  classical
  exact ∑ a : Assignment C t,
    if root t a = c then (if Local allowed rel t a then weight v e t a else 0) else 0

theorem sum_assignment_fork (l r : Tree)
    (f : Assignment C (.fork l r) → R) :
    (∑ a, f a) = ∑ c : C, ∑ a : Assignment C l, ∑ b : Assignment C r,
      f (c, a, b) := by
  classical
  calc
    _ = ∑ p : C × Assignment C l × Assignment C r, f p :=
      Fintype.sum_equiv
        (show Assignment C (.fork l r) ≃ (C × Assignment C l × Assignment C r)
          from Equiv.refl _) _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]

 theorem extension_sum (allowed : Tree → C → Prop) (rel : C → C → Prop)
    (v : Tree → C → R) (e : C → C → R) (t : Tree) (c : C) :
    (∑ d, if rel c d then e c d * localSum allowed rel v e t d else 0) =
      ∑ a : Assignment C t,
        if Local allowed rel t a ∧ rel c (root t a)
        then e c (root t a) * weight v e t a else 0 := by
  classical
  have h := partition_by_root (root t)
    (fun a => if Local allowed rel t a then weight v e t a else 0)
    (fun d => if rel c d then e c d else 0)
  simpa only [localSum, ite_mul, zero_mul, mul_ite, mul_zero,
    ← ite_and, and_comm] using h

/-- The convolution DP equals the sum over all mappings with local constraints. -/
theorem dp_eq_localSum (allowed : Tree → C → Prop) (rel : C → C → Prop)
    (v : Tree → C → R) (e : C → C → R) (t : Tree) :
    ∀ c, dp allowed rel v e t c = localSum allowed rel v e t c := by
  classical
  induction t with
  | leaf x =>
      intro c
      change (if allowed (.leaf x) c then v (.leaf x) c else 0) =
        ∑ a : C, if a = c then (if allowed (.leaf x) a then v (.leaf x) a else 0) else 0
      simp
  | fork l r il ir =>
      intro c
      rw [dp.eq_2]
      simp_rw [il, ir, extension_sum]
      unfold localSum
      rw [sum_assignment_fork]
      simp only [root.eq_2, Finset.sum_ite_irrel, Finset.sum_const_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      simp only [Local.eq_2, weight.eq_2]
      by_cases h : allowed (.fork l r) c
      · simp only [h, ite_true, true_and]
        rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b hb
        by_cases h1 : Local allowed rel l a
        <;> by_cases h2 : Local allowed rel r b
        <;> by_cases h3 : rel c (root l a)
        <;> by_cases h4 : rel c (root r b)
        <;> simp [h1,h2,h3,h4, mul_assoc]
      · simp [h]

/-- Correctness against the global mapping definition, for a transitive ancestry
constraint. The concrete species-cell relation satisfies this hypothesis. -/
theorem dp_eq_specification (allowed : Tree → C → Prop) (rel : C → C → Prop)
    (htrans : ∀ {a b c : C}, rel a b → rel b c → rel a c)
    (v : Tree → C → R) (e : C → C → R) (t : Tree) (c : C) :
    dp allowed rel v e t c = specification allowed rel v e t c := by
  classical
  rw [dp_eq_localSum]
  unfold localSum specification
  apply Finset.sum_congr rfl
  intro a ha
  rw [global_iff_local (allowed := allowed) (rel := rel) htrans]
  by_cases h1 : root t a = c <;> by_cases h2 : Local allowed rel t a
  <;> simp [h1,h2]

end GDLCount.Tree
