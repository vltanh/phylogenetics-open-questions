module

public import NMCBalls.Defs
public import GDLCount.Counting

@[expose] public section

namespace NMCBalls.Tree

open GDLCount
open GDLCount.Tree

variable {C R : Type*} [Fintype C] [CommSemiring R]

noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p

noncomputable def localSum (allowed : GDLCount.Tree → C → Prop) (rel : C → C → Prop)
    (v : GDLCount.Tree → C → C → R) (e : C → C → R)
    (t : GDLCount.Tree) (b : Assignment C t) (c : C) : R := by
  classical
  exact ∑ a : Assignment C t,
    if root t a = c then (if Local allowed rel t a then weight v e t b a else 0) else 0

theorem extension_sum (allowed : GDLCount.Tree → C → Prop) (rel : C → C → Prop)
    (v : GDLCount.Tree → C → C → R) (e : C → C → R)
    (t : GDLCount.Tree) (b : Assignment C t) (c : C) :
    (∑ d, if rel c d then e c d * localSum allowed rel v e t b d else 0) =
      ∑ a : Assignment C t,
        if Local allowed rel t a ∧ rel c (root t a)
        then e c (root t a) * weight v e t b a else 0 := by
  classical
  have h := partition_by_root (root t)
    (fun a => if Local allowed rel t a then weight v e t b a else 0)
    (fun d => if rel c d then e c d else 0)
  simpa only [localSum, ite_mul, zero_mul, mul_ite, mul_zero,
    ← ite_and, and_comm] using h

theorem dp_eq_localSum (allowed : GDLCount.Tree → C → Prop) (rel : C → C → Prop)
    (v : GDLCount.Tree → C → C → R) (e : C → C → R)
    (t : GDLCount.Tree) :
    ∀ b c, dp allowed rel v e t b c = localSum allowed rel v e t b c := by
  classical
  induction t with
  | leaf x =>
      intro b c
      change (if allowed (.leaf x) c then v (.leaf x) b c else 0) =
        ∑ a : C, if a = c then (if allowed (.leaf x) a then v (.leaf x) b a else 0) else 0
      simp
  | fork l r il ir =>
      intro b c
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
        intro d hd
        by_cases h1 : Local allowed rel l a
        <;> by_cases h2 : Local allowed rel r d
        <;> by_cases h3 : rel c (root l a)
        <;> by_cases h4 : rel c (root r d)
        <;> simp [h1, h2, h3, h4, mul_assoc]
      · simp [h]

/-- Arbitrary-position anchors preserve the weighted mapping identity. -/
theorem dp_eq_specification (allowed : GDLCount.Tree → C → Prop) (rel : C → C → Prop)
    (htrans : ∀ {a b c : C}, rel a b → rel b c → rel a c)
    (v : GDLCount.Tree → C → C → R) (e : C → C → R)
    (t : GDLCount.Tree) (b : Assignment C t) (c : C) :
    dp allowed rel v e t b c = specification allowed rel v e t b c := by
  classical
  rw [dp_eq_localSum]
  unfold localSum specification
  apply Finset.sum_congr rfl
  intro a ha
  rw [global_iff_local (allowed := allowed) (rel := rel) htrans]
  by_cases h1 : root t a = c <;> by_cases h2 : Local allowed rel t a
  <;> simp [h1, h2]

theorem weight_X_eq (v : GDLCount.Tree → C → C → ℕ) (e : C → C → ℕ)
    (t : GDLCount.Tree) (b a : Assignment C t) :
    weight (fun t b c => (Polynomial.X : Polynomial ℕ) ^ v t b c)
      (fun c d => (Polynomial.X : Polynomial ℕ) ^ e c d) t b a =
      (Polynomial.X : Polynomial ℕ) ^ cost v e t b a := by
  induction t with
  | leaf x => rfl
  | fork l r il ir => simp [weight, cost, il, ir, pow_add]

theorem cost_bound (v : GDLCount.Tree → C → C → ℕ) (W : ℕ)
    (hv : ∀ t b c, v t b c ≤ W)
    (t : GDLCount.Tree) (b a : Assignment C t) :
    cost v (fun _ _ => 0) t b a ≤ t.size * W := by
  induction t with
  | leaf x => simpa [cost, GDLCount.Tree.size] using hv (.leaf x) b a
  | fork l r il ir =>
      have hl := il b.2.1 a.2.1
      have hr := ir b.2.2 a.2.2
      have hroot := hv (.fork l r) b.1 a.1
      simp only [cost.eq_2, zero_add, GDLCount.Tree.size, Nat.add_mul, one_mul]
      exact Nat.add_le_add (Nat.add_le_add hroot hl) hr

end NMCBalls.Tree
