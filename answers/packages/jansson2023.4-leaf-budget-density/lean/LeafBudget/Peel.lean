module

public import LeafBudget.Binary
public import LeafBudget.Main

@[expose] public section
namespace LeafBudget
noncomputable section
attribute [local instance] Classical.propDecidable
open Finset

variable {U V S A B C X Y : Labels} {H K G : Family}

variable {ι : Type*} {I : Finset ι} {t : ι → Triplet} {w : ι → ℚ}

theorem first_sum (I : Finset ι) (t : ι → Triplet) (w : ι → ℚ) (S : Labels) :
    ∑ x ∈ S, firstWeight I t w S x = mass I t w S := by
  unfold firstWeight mass
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  by_cases h : support (t i) ⊆ S
  · simp [h, ((support_iff _).mp h).2.2]
  · simp [h]

theorem lost_sum (w : ι → ℚ) (S : Labels) (p : ∀ i ∈ I, Proper (t i)) :
    (∑ x ∈ S, (mass I t w S - mass I t w (S.erase x))) = 3 * mass I t w S := by
  unfold mass
  simp only [← sum_sub_distrib]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro i hi
  by_cases h : support (t i) ⊆ S
  · have e (x : ℕ) : support (t i) ⊆ S.erase x ↔ x ∉ support (t i) := by
      constructor
      · exact fun a z => notMem_erase _ _ (a z)
      · exact fun a y hy => mem_erase.mpr ⟨fun eq => a (eq ▸ hy), h hy⟩
    have n : (support (t i)).card = 3 := by
      obtain ⟨l, o, r⟩ := p i hi
      simp [support, l, o, r]
    have f : S.filter (fun x => x ∈ support (t i)) = support (t i) := by
      ext x
      exact mem_filter.trans (and_iff_right_of_imp fun hx => h hx)
    calc
      _ = ∑ x ∈ S, if x ∈ support (t i) then w i else 0 := by
        apply sum_congr rfl
        intro x _
        by_cases a : x ∈ support (t i) <;> simp [h, e, a]
      _ = _ := by rw [← sum_filter, f, sum_const, n, nsmul_eq_mul]; simp [h]
  · have e (x : ℕ) : ¬ support (t i) ⊆ S.erase x :=
      fun h' => h (h'.trans (erase_subset _ _))
    simp [e, h]

theorem good_first (w : ι → ℚ) (p : ∀ i ∈ I, Proper (t i)) (s : S.Nonempty) :
    ∃ x ∈ S, 0 ≤ credit I t w S x := by
  have zero : ∑ x ∈ S, credit I t w S x = 0 := by
    rw [show credit I t w S = fun x => 3 * firstWeight I t w S x -
      (mass I t w S - mass I t w (S.erase x)) from rfl, sum_sub_distrib, ← mul_sum,
      first_sum, lost_sum w S p, sub_self]
  by_contra! hn
  exact (ne_of_lt (sum_neg hn s)) zero

theorem peeled_weight (hw : ∀ i ∈ I, 0 ≤ w i) (p : ∀ i ∈ I, Proper (t i))
    {x : ℕ} (hx : x ∈ S) :
    firstWeight I t w S x ≤ cutWeight I t w {x} (S.erase x) := by
  unfold firstWeight cutWeight
  apply sum_le_sum
  intro i hi
  split
  next h =>
    obtain ⟨a, b, c⟩ := (support_iff _).mp h.1
    obtain ⟨_, d, e⟩ := p _ hi
    rw [h.2] at d e
    have he : ({x} : Labels) ∪ S.erase x = S := by simp [hx]
    have hc : Cross {x} (S.erase x) (t i) :=
      ⟨by rw [he]; exact h.1, fun l => d (mem_singleton.mp ((support_iff _).mp l).1),
        fun g => (mem_erase.mp ((support_iff _).mp g).2.2).1 h.2,
        Or.inr ⟨mem_erase.mpr ⟨d, a⟩, mem_erase.mpr ⟨e, b⟩⟩⟩
    rw [ite_eq_left hc]
  next => split
          · exact hw i hi
          · exact le_rfl

theorem one_third (hw : ∀ i ∈ I, 0 ≤ w i) (p : ∀ i ∈ I, Proper (t i))
    (s : S.Nonempty) :
    ∃ H, Comb S H ∧ TreeOn S H ∧ mass I t w S ≤ 3 * score I t w S H := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain ⟨x, hx, best⟩ := good_first w p s
    have leaf : TreeOn {x} {{x}} := by simp [TreeOn, Laminar]
    have nonneg : 0 ≤ score I t w {x} {{x}} := by
      unfold score
      exact sum_nonneg fun i hi => by split <;> simp [hw i hi]
    rcases (S.erase x).eq_empty_or_nonempty with e | ne
    · have eq : S = {x} := by
        rw [← insert_erase hx, e, insert_empty_eq]
      subst S
      refine ⟨_, Comb.endLeaf x, leaf, ?_⟩
      have z : mass I t w {x} = 0 := by
        unfold mass
        apply sum_eq_zero
        intro i hi
        have no : ¬ support (t i) ⊆ {x} := by
          intro a
          obtain ⟨u, v, _⟩ := (support_iff _).mp a
          exact (p _ hi).1 ((mem_singleton.mp u).trans (mem_singleton.mp v).symm)
        exact ite_eq_right no
      rw [z]
      exact mul_nonneg (by norm_num) nonneg
    · obtain ⟨K, cb, tr, le⟩ := ih _ (erase_ssubset hx) ne
      have d : Disjoint ({x} : Labels) (S.erase x) :=
        disjoint_singleton_left.mpr (notMem_erase _ _)
      have comb := Comb.step x (notMem_erase _ _) cb
      have tree := fork_tree leaf tr d
      have score' := fork_score I t w leaf tr d
      have e : ({x} : Labels) ∪ S.erase x = S := by simp [hx]
      rw [e] at comb tree score'
      refine ⟨_, comb, tree, ?_⟩
      rw [score']
      unfold credit at best
      linarith [peeled_weight hw p hx]

theorem approximate {r : ℚ} (hr : 0 ≤ r) (hw : ∀ i ∈ I, 0 ≤ w i)
    (p : ∀ i ∈ I, Proper (t i)) {k : ℕ} (s : BudgetFeasible U k S)
    (density : ∀ A, BudgetFeasible U k A → r * mass I t w A ≤ mass I t w S) :
    ∃ H, Comb S H ∧ TreeOn S H ∧
      ∀ A K, BudgetFeasible U k A → TreeOn A K →
        r * score I t w A K ≤ 3 * score I t w S H := by
  obtain ⟨H, comb, tree, bd⟩ := one_third hw p s.2.2
  exact ⟨H, comb, tree, fun A K a _ =>
    (mul_le_mul_of_nonneg_left (score_le_mass I t w hw A K) hr).trans
      ((density A a).trans bd)⟩

end
end LeafBudget
