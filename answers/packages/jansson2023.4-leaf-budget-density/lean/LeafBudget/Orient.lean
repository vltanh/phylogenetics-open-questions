module

public import LeafBudget.Peel

@[expose] public section
namespace LeafBudget
noncomputable section
attribute [local instance] Classical.propDecidable
open Finset

variable {U V S A B C X Y : Labels} {H K G : Family}

theorem same_support (ht : TreeOn S H) {u v : Triplet}
    (hu : Proper u) (hv : Proper v) (au : u.left < u.right) (av : v.left < v.right)
    (h : Displays S H u) (k : Displays S H v) (e : support u = support v) : u = v := by
  obtain ⟨_, A, ha, ul, ur, uo⟩ := h
  obtain ⟨_, B, hb, vl, vr, vo⟩ := k
  have x : u.left ∈ support v := by rw [← e]; simp [support]
  have y : u.right ∈ support v := by rw [← e]; simp [support]
  have z : u.out ∈ support v := by rw [← e]; simp [support]
  have r : v.out ∈ support u := by rw [e]; simp [support]
  simp only [support, mem_insert, mem_singleton] at x y z r
  obtain ⟨_, u1, u2⟩ := hu
  obtain ⟨_, v1, v2⟩ := hv
  have eq : u.out = v.out := by
    rcases ht.2.2.2.2 A ha B hb with a | b | d
    · have l := a ul
      have m := a ur
      grind
    · have l := b vl
      have m := b vr
      grind
    · have l := disjoint_left.mp d ul
      have m := disjoint_left.mp d ur
      grind
  cases u
  cases v
  congr 1 <;> grind

variable {ι : Type*} {I J : Finset ι} {t : ι → Triplet} {w : ι → ℚ}

theorem representatives (ht : TreeOn S H)
    (hw : ∀ i ∈ I, 0 ≤ w i) (pr : ∀ i ∈ I, Proper (t i))
    (order : ∀ i ∈ I, (t i).left < (t i).right)
    (unique : Set.InjOn t (I : Set ι)) (sub : J ⊆ I)
    (r : ι → ι) (rep : ∀ i ∈ I,
      r i ∈ J ∧ support (t (r i)) = support (t i) ∧ w i ≤ w (r i)) :
    score I t w S H ≤ mass J t w S := by
  classical
  let D := I.filter fun i => Displays S H (t i)
  let M := J.filter fun i => support (t i) ⊆ S
  have incl : D.image r ⊆ M := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    obtain ⟨a, b⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨(rep i a).1, by rw [(rep i a).2.1]; exact b.1⟩
  have one : Set.InjOn r (D : Set ι) := by
    intro i hi j hj e
    obtain ⟨a, b⟩ := mem_filter.mp hi
    obtain ⟨c, d⟩ := mem_filter.mp hj
    apply unique a c
    apply same_support ht (pr i a) (pr j c) (order i a) (order j c) b d
    rw [← (rep i a).2.1, ← (rep j c).2.1, e]
  unfold score mass
  rw [← sum_filter, ← sum_filter]
  calc
    ∑ i ∈ D, w i ≤ ∑ i ∈ D, w (r i) :=
      sum_le_sum fun i hi => (rep i (mem_filter.mp hi).1).2.2
    _ = ∑ i ∈ D.image r, w i := (sum_image one).symm
    _ ≤ ∑ i ∈ M, w i :=
      sum_le_sum_of_subset_of_nonneg incl fun i hi _ => hw i (sub (mem_filter.mp hi).1)

theorem orient_approx (hw : ∀ i ∈ I, 0 ≤ w i) (p : ∀ i ∈ I, Proper (t i))
    (order : ∀ i ∈ I, (t i).left < (t i).right)
    (unique : Set.InjOn t (I : Set ι)) (sub : J ⊆ I)
    (r : ι → ι) (rep : ∀ i ∈ I,
      r i ∈ J ∧ support (t (r i)) = support (t i) ∧ w i ≤ w (r i))
    {k : ℕ} (s : BudgetFeasible U k S) {z : ℚ} (hz : 0 ≤ z)
    (density : ∀ A, BudgetFeasible U k A → z * mass J t w A ≤ mass J t w S) :
    ∃ H, Comb S H ∧ TreeOn S H ∧
      ∀ A K, BudgetFeasible U k A → TreeOn A K →
        z * score I t w A K ≤ 3 * score I t w S H := by
  obtain ⟨H, comb, tree, bd⟩ := one_third hw p s.2.2
  have le : mass J t w S ≤ mass I t w S := by
    unfold mass
    apply sum_le_sum_of_subset_of_nonneg sub
    intro i hi _
    split
    · exact hw i hi
    · exact le_rfl
  refine ⟨H, comb, tree, fun A K a h => ?_⟩
  exact (mul_le_mul_of_nonneg_left (representatives h hw p order unique sub r rep) hz).trans
    ((density A a).trans (le.trans bd))

end
end LeafBudget
