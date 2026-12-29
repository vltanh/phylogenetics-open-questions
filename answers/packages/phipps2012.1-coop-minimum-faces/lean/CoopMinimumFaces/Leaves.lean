module

public import CoopMinimumFaces.Graft

set_option autoImplicit false

@[expose] public section

namespace CoopMinimumFaces

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

open Equiv Equiv.Perm CombinatorialMap

variable {D : Type}  {M N : CombinatorialMap D} {x y z a : D} {p q : List D}
  {w : D → ℚ} {n : ℕ} {t : Fin n → D} {d : MetricTable}

variable [Finite D] {b : D} {i j : Fin n}

namespace Slot

variable (S : Slot M w t i a b)

theorem lenA : S.len a = 0 := by simp [len, CombinatorialMap.darts, S.emptyA]
theorem lenB : S.len b = 0 := by simp [len, CombinatorialMap.darts, S.emptyB]
theorem len_eq (hx : x ∈ M.darts) : S.len x = w x := by simp [len, hx]

theorem layout : Layout S.add S.len S.mark := by
  have live : ∀ j, S.mark j ∈ S.add.darts := by
    intro j
    by_cases e : j = i
    · rw [e, S.at_i]; exact S.activeB
    · rw [S.at_j e]; exact S.old (S.live _)
  refine ⟨⟨?_, ?_⟩, live, ?_, S.order, S.joins, isPlanar_insertEdge S.plane (Or.inr (Or.inl rfl))⟩
  · intro x _
    unfold len
    split
    · rename_i hx
      exact S.nonneg hx
    · exact le_rfl
  · intro x hx
    rw [S.darts] at hx
    rcases hx with h | h | h
    · rw [h, S.revA, S.lenA, S.lenB]
    · rw [h, S.revB, S.lenA, S.lenB]
    · rw [S.rev_old h, S.len_eq h, S.len_eq (rev_active h), S.rev h]
  · intro j k e
    by_cases h : j = i
    · rw [h, S.at_i] at e
      by_cases g : k = i
      · exact h.trans g.symm
      · rw [S.at_j g] at e
        exact (ne_of_mem_darts (S.live k) S.emptyB (S.tip e)).elim
    · rw [S.at_j h] at e
      by_cases g : k = i
      · rw [g, S.at_i] at e
        exact (ne_of_mem_darts (S.live j) S.emptyB (S.tip e.symm)).elim
      · rw [S.at_j g] at e
        exact S.sep ((S.unchanged (S.live _) (S.live _)).mp e)

theorem project : projects S.add S.len S.mark M w t := by
  intro f hf
  refine ⟨f, ⟨?_, ?_⟩, ?_⟩
  · intro x y hx hy h
    exact hf.constant (S.old hx) (S.old hy) ((S.unchanged hx hy).mpr h)
  · intro x hx
    have h := hf.slope (S.old hx)
    rw [S.rev_old hx, S.len_eq hx] at h
    exact h
  · intro j
    by_cases e : j = i
    · rw [e, S.at_i]
      have h := hf.slope S.activeB
      rw [S.revB, S.lenB, abs_nonpos_iff, sub_eq_zero] at h
      exact h.trans (hf.constant S.activeA (S.old (S.live i)) (sameVertex_of_rot_eq S.rotA))
    · rw [S.at_j e]

theorem extend : projects M w t S.add S.len S.mark := by
  intro f hf
  let g := fun y => if y ∈ M.darts then f y else f (t i)
  have ha : a ∉ M.darts := fun h => h S.emptyA
  have hb : b ∉ M.darts := fun h => h S.emptyB
  have rep : ∀ x ∈ S.add.darts, x ≠ b → ∃ y ∈ M.darts, S.add.SameVertex x y ∧ g x = f y := by
    intro x hx he
    rw [S.darts] at hx
    rcases hx with h | h | h
    · rw [h]
      exact ⟨_, S.live i, sameVertex_of_rot_eq S.rotA, by simp [g, ha]⟩
    · exact (he h).elim
    · exact ⟨_, h, SameCycle.refl _ _, by simp [g,h]⟩
  refine ⟨g, ⟨?_, ?_⟩, ?_⟩
  · intro x y hx hy h
    by_cases ex : x = b
    · rw [ex] at h
      rw [ex, S.tip h]
    by_cases ey : y = b
    · rw [ey] at h
      exact (ex (S.tip h.symm)).elim
    obtain ⟨u, hu, eu, ex⟩ := rep x hx ex
    obtain ⟨v, hv, ev, ey⟩ := rep y hy ey
    rw [ex, ey]
    exact hf.constant hu hv ((S.unchanged hu hv).mp (eu.symm.trans (h.trans ev)))
  · intro x hx
    rw [S.darts] at hx
    rcases hx with h | h | h
    · rw [h, S.revA, S.lenA]
      simp [g,ha,hb]
    · rw [h, S.revB, S.lenB]
      simp [g,ha,hb]
    · rw [S.rev_old h, S.len_eq h]
      simpa [g,h,rev_active h] using hf.slope h
  · intro j
    by_cases e : j = i
    · rw [e, S.at_i]
      simp [g,hb]
    · rw [S.at_j e]
      simp [g, S.live j]

end Slot

theorem add_tips (A B : Fin n → D) (ia : Function.Injective A) (ib : Function.Injective B)
    (ne : ∀ i j, A i ≠ B j) (W : Finset (Fin n)) (L : Layout M w t) (h : models M w t d)
    (ha : ∀ i ∈ W, A i ∉ M.darts) (hb : ∀ i ∈ W, B i ∉ M.darts)
    (done : ∀ i ∉ W, M.rot (t i) = t i) :
    ∃ (N : CombinatorialMap D) (v : D → ℚ) (s : Fin n → D), Basis N v s d ∧ genusRank N = genusRank M := by
  induction W using Finset.induction_on generalizing M w t with
  | empty =>
    exact ⟨M, w, t, ⟨L, fun i => done i (notMem_empty _), h⟩, rfl⟩
  | @insert i W hi ih =>
    have S : Slot M w t i (A i) (B i) := ⟨L,
      by_contra fun h' => ha i (mem_insert_self _ _) h',
      by_contra fun h' => hb i (mem_insert_self _ _) h', ne _ _⟩
    have ha' : ∀ j ∈ W, A j ∉ S.add.darts := by
      intro j hj
      rw [S.darts]
      have hji : j ≠ i := fun e => hi (e ▸ hj)
      exact fun h => h.elim (ia.ne hji) (fun h => h.elim (ne j i) (ha j (mem_insert_of_mem hj)))
    have hb' : ∀ j ∈ W, B j ∉ S.add.darts := by
      intro j hj
      rw [S.darts]
      have hji : j ≠ i := fun e => hi (e ▸ hj)
      exact fun h => h.elim (ne i j).symm (fun h => h.elim (ib.ne hji) (hb j (mem_insert_of_mem hj)))
    have done' : ∀ j ∉ W, S.add.rot (S.mark j) = S.mark j := by
      intro j hj
      by_cases he : j = i
      · rw [he, S.at_i, S.rotB]
      · exact S.leaf_other he (done _ (by simp [hj,he]))
    obtain ⟨N, v, s, H, e⟩ := ih S.layout (h.transfer L S.layout S.extend S.project) ha' hb' done'
    exact ⟨N, v, s, H, e.trans S.rank⟩

end
end CoopMinimumFaces
