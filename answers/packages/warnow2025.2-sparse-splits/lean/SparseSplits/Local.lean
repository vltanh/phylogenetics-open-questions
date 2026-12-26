module
public import SparseSplits.Costs
public import SparseSplits.Realize
import Mathlib.Tactic
@[expose] public noncomputable section
namespace SparseSplits
open Finset Filter
open scoped Classical

private lemma fallback {n g : ℕ} (taxa : 2 ≤ n) (N : Candidate n) (h : N.valid g) :
    ∃ s, N.2.displays s := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  exact ⟨_, shows_pendant N.2 h i j (by simp [i,j])⟩

private lemma column_conflict {n m : ℕ} (X : Alignment n m) (Y : Panel n m) (j : Fin m) :
    j ∈ conflicts (columnGroups n m) X Y ↔ ¬agrees (X j) (Y j) := by
  simp [conflicts, columnGroups, agrees]

theorem column_spec {n m g : ℕ} (taxa : 2 ≤ n) (N : Candidate n) (h : N.valid g)
    (X : Alignment n m) (b : ℕ) :
    N.fits (columnGroups n m) X b ↔ (misses N X).card ≤ b := by
  constructor
  · rintro ⟨Y,hy,le⟩
    refine (card_le_card ?_).trans le
    intro j hj
    exact (column_conflict X Y j).mpr fun a => (mem_filter.mp hj).2 ⟨Y j,hy j,a⟩
  · intro le
    have chooseColumn (j : Fin m) :
        ∃ s, N.2.displays s ∧ (j ∉ misses N X → agrees (X j) s) := by
      by_cases hj : j ∈ misses N X
      · obtain ⟨s,hs⟩ := fallback taxa N h
        exact ⟨s,hs,fun ne => (ne hj).elim⟩
      · have ex : ∃ s, N.2.displays s ∧ agrees (X j) s :=
          by_contra fun ne => hj (mem_filter.mpr ⟨mem_univ _,ne⟩)
        obtain ⟨s,hs,a⟩ := ex
        exact ⟨s,hs,fun _ => a⟩
    choose Y hy agree using chooseColumn
    refine ⟨Y,hy,(card_le_card ?_).trans le⟩
    intro j hj
    exact by_contra fun ne => (column_conflict X Y j).mp hj (agree j ne)

private lemma panel_loss {n m : ℕ} (X : Alignment n m) (Y : Panel n m) :
    (conflicts (cellGroups n m) X Y).card = ∑ j, cellLoss (X j) (Y j) := by
  unfold conflicts cellLoss
  simp_rw [card_filter]
  rw [Fintype.sum_prod_type]
  simp [cellGroups, and_assoc]

theorem cell_spec {n m g : ℕ} (taxa : 2 ≤ n) (N : Candidate n) (h : N.valid g)
    (X : Alignment n m) (b : ℕ) :
    N.fits (cellGroups n m) X b ↔ ∑ j, minLoss N (X j) ≤ b := by
  constructor
  · rintro ⟨Y,hy,le⟩
    rw [panel_loss] at le
    refine le_trans ?_ le
    refine sum_le_sum fun j _ => ?_
    exact Nat.sInf_le ⟨Y j,hy j,rfl⟩
  · intro le
    obtain ⟨s,hs⟩ := fallback taxa N h
    have attain (j : Fin m) : ∃ t, N.2.displays t ∧ cellLoss (X j) t = minLoss N (X j) :=
      Nat.sInf_mem (s := {k | ∃ t, N.2.displays t ∧ cellLoss (X j) t = k})
        ⟨_,s,hs,rfl⟩
    choose Y hy eq using attain
    refine ⟨Y,hy,?_⟩
    rw [panel_loss]
    exact (sum_congr rfl (fun j _ => eq j)).le.trans le

end SparseSplits
