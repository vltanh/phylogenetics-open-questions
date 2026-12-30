module

public import CompatibleCuts.Input
public import CompatibleCuts.TwoNodes
public import CompatibleCuts.ManyNodes

@[expose] public section
namespace CompatibleCuts

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem two_node_threshold (E : Finset (V × V)) (hn : 2 ≤ Fintype.card V) (b : ℕ) :
    TreeThreshold E 2 b ↔ CutThreshold E 2 b := by
  constructor
  · rintro ⟨H, hH, hcard, hb⟩
    obtain ⟨c, hc⟩ := two_node_extract H hH hcard E
    exact ⟨c, hb.trans hc⟩
  · rintro ⟨c, hc⟩
    obtain ⟨H, hH, hcard, hb⟩ := two_node_construct E c hn
    exact ⟨H, hH, hcard, hc.trans hb⟩

theorem many_node_threshold (E : Finset (V × V)) {k : ℕ} (hk : 2 ≤ k)
    (hn : k ≤ Fintype.card V) (b : ℕ) :
    TreeThreshold E (k + 1) (2 * b) ↔ CutThreshold E k b := by
  constructor
  · rintro ⟨H, hH, hcard, hb⟩
    obtain ⟨c, hc⟩ := many_node_extract H hH hk hcard E
    exact ⟨c, by omega⟩
  · rintro ⟨c, hc⟩
    obtain ⟨H, hH, hcard, hb⟩ := many_node_construct E hk hn c
    exact ⟨H, hH, hcard, (Nat.mul_le_mul_left 2 hc).trans hb⟩

theorem cutScore_le_opt (E : Finset (V × V)) {k : ℕ} (c : V → Fin k) :
    cutScore E c ≤ cutOpt E k := by
  classical
  exact Finset.le_sup (mem_univ c)

omit [DecidableEq V] in
theorem score_le_opt (E : Finset (V × V)) (H : Hierarchy V) (hH : IsTree H)
    {q : ℕ} (hcard : H.card = q) : score H E ≤ treeOpt E q := by
  classical
  let S := (univ : Finset (Hierarchy V)).filter (fun H => IsTree H ∧ H.card = q)
  have hmem : H ∈ S := mem_filter.mpr ⟨mem_univ H, hH, hcard⟩
  exact Finset.le_sup (s := S) (f := fun H => score H E) hmem

theorem cutOpt_achieved (E : Finset (V × V)) {k : ℕ} (hk : 0 < k) :
    ∃ c : V → Fin k, cutOpt E k = cutScore E c := by
  classical
  let zero : V → Fin k := fun _ => ⟨0, hk⟩
  obtain ⟨c, _, hc⟩ := (univ : Finset (V → Fin k)).exists_max_image (cutScore E)
    ⟨zero, mem_univ _⟩
  refine ⟨c, le_antisymm ?_ (cutScore_le_opt E c)⟩
  exact Finset.sup_le (fun d _ => hc d (mem_univ _))

omit [DecidableEq V] in
theorem treeOpt_upper (E : Finset (V × V)) (q b : ℕ)
    (hb : ∀ H, IsTree H → H.card = q → score H E ≤ b) : treeOpt E q ≤ b := by
  classical
  apply Finset.sup_le
  intro H hH
  exact hb H (mem_filter.mp hH).2.1 (mem_filter.mp hH).2.2

theorem two_node_optimum (E : Finset (V × V)) (hn : 2 ≤ Fintype.card V) :
    treeOpt E 2 = cutOpt E 2 := by
  apply le_antisymm
  · apply treeOpt_upper
    intro H hH hcard
    obtain ⟨c, hc⟩ := two_node_extract H hH hcard E
    exact hc.trans (cutScore_le_opt E c)
  · obtain ⟨c, hc⟩ := cutOpt_achieved E (by decide : 0 < 2)
    obtain ⟨H, hH, hcard, hb⟩ := two_node_construct E c hn
    rw [hc]
    exact hb.trans (score_le_opt E H hH hcard)

/-- For every `k≥2`, compression into `k+1` internal nodes is exactly twice MAX k-CUT. -/
theorem many_node_optimum (E : Finset (V × V)) {k : ℕ} (hk : 2 ≤ k)
    (hn : k ≤ Fintype.card V) : treeOpt E (k + 1) = 2 * cutOpt E k := by
  apply le_antisymm
  · apply treeOpt_upper
    intro H hH hcard
    obtain ⟨c, hc⟩ := many_node_extract H hH hk hcard E
    exact hc.trans (Nat.mul_le_mul_left 2 (cutScore_le_opt E c))
  · obtain ⟨c, hc⟩ := cutOpt_achieved E (show 0 < k by omega)
    obtain ⟨H, hH, hcard, hb⟩ := many_node_construct E hk hn c
    rw [hc]
    exact hb.trans (score_le_opt E H hH hcard)

omit [DecidableEq V] in
theorem one_node_optimum (E : Finset (V × V)) : treeOpt E 1 = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply treeOpt_upper
  intro H hH hcard
  obtain ⟨A, hA⟩ := card_eq_one.mp hcard
  have heq : A = (univ : Finset (Taxon V)) := by
    have hm := hH.1
    rw [hA] at hm
    exact (mem_singleton.mp hm).symm
  subst A
  rw [hA]
  simp [score, indicator, PrivateDisplay, Displays]

end CompatibleCuts
