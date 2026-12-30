module

public import LocusQuartets.RootPending
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace LocusQuartets.Root

open scoped Classical

/-- Rank weight contributed by a first merger inside the indicated subtree. -/
def after (F : Finset Tree) (t : Tree) (p : Tree × Tree) : ℕ :=
  if orderedJoin p.1 p.2 ∈ t.nodes then ways (step F p.1 p.2) t else 0

def atRoot (l r : Tree) (p : Tree × Tree) : ℕ :=
  if orderedJoin p.1 p.2 = l.join r then 1 else 0

/-- A first merger in one child leaves one fewer position for its
mergers in the shuffle. The other child may use any of its rankings. -/
theorem after_join {F : Finset Tree} {m : ℕ} {l r : Tree} {p : Tree × Tree}
    (hf : Forest F) (hp : p ∈ F.offDiag) (ht : (l.join r).On m) :
    after F (l.join r) p = atRoot l r p +
      ((pending F l - 1) + pending F r).choose (pending F l - 1) * ways F r * after F l p +
      (pending F l + (pending F r - 1)).choose (pending F l) * ways F l * after F r p := by
  obtain ⟨x,y⟩ := p
  cases ht with
  | join _ hd _ hl hr =>
    have hs := Tree.nodes_disjoint hl hr hd
    simp only [after, atRoot]
    by_cases eq : orderedJoin x y = l.join r
    · have h₁ : l.join r ∉ l.nodes := by
        intro h
        have := Tree.node_le h
        rw [Tree.mergers] at this
        omega
      have h₂ : l.join r ∉ r.nodes := by
        intro h
        have := Tree.node_le h
        rw [Tree.mergers] at this
        omega
      have mem : l.join r ∈ step F x y := Finset.mem_insert.mpr (Or.inl eq.symm)
      simp only [eq, Tree.root_mem, ways_done mem, h₁, h₂, ite_true, ite_false,
        mul_zero, add_zero]
    by_cases h : orderedJoin x y ∈ (l.join r).nodes
    · have hn : l.join r ∉ step F x y := by simp [step, Ne.symm eq, hf.unfinished hp h]
      rw [ite_eq_left h, ite_eq_right eq, ways, ite_eq_right hn, zero_add]
      rw [Tree.nodes, Finset.mem_insert, Finset.mem_union] at h
      rcases h with e|h|h
      · contradiction
      · have hn' := Finset.disjoint_left.mp hs h
        have hsub := pending_step hf hp hl h
        obtain ⟨h₁, h₂⟩ := untouched (F := F) hs h
        rw [ite_eq_left h, ite_eq_right hn', h₁, h₂, hsub, Nat.add_sub_cancel, mul_zero, add_zero]
        ac_rfl
      · have hn' := Finset.disjoint_left.mp hs.symm h
        have hsub := pending_step hf hp hr h
        obtain ⟨h₁, h₂⟩ := untouched (F := F) hs.symm h
        rw [ite_eq_left h, ite_eq_right hn', h₁, h₂, hsub, Nat.add_sub_cancel, mul_zero, zero_add]
    · have h₁ : orderedJoin x y ∉ l.nodes := fun hl => h (by
        rw [Tree.nodes]
        exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hl))
      have h₂ : orderedJoin x y ∉ r.nodes := fun hr => h (by
        rw [Tree.nodes]
        exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hr))
      simp only [h, eq, h₁, h₂, ite_false, mul_zero, add_zero]

theorem root_orientations {l r : Tree} (h : l.mask < r.mask) (p : Tree × Tree) :
    atRoot l r p = (if p = (l,r) then 1 else 0) + (if p = (r,l) then 1 else 0) := by
  obtain ⟨x,y⟩ := p
  have ne : l ≠ r := by rintro rfl; exact Nat.lt_irrefl _ h
  by_cases e : (x,y) = (l,r)
  · cases e
    simp [atRoot, orderedJoin, h, ne]
  by_cases e' : (x,y) = (r,l)
  · cases e'
    simp [atRoot, orderedJoin, Nat.not_lt.mpr h.le, ne.symm]
  have no : orderedJoin x y ≠ l.join r := by
    intro hs
    unfold orderedJoin at hs
    split at hs
    · cases hs; contradiction
    · cases hs; contradiction
  simp only [atRoot, no, e, e', ite_false, add_zero]

theorem sum_atRoot {l r : Tree} (h : l.mask < r.mask) (F : Finset Tree) :
    ∑ p ∈ F.offDiag, atRoot l r p = if l ∈ F ∧ r ∈ F then 2 else 0 := by
  have ne : l ≠ r := by rintro rfl; exact Nat.lt_irrefl _ h
  simp only [root_orientations h, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_offDiag]
  by_cases hl : l ∈ F <;> by_cases hr : r ∈ F <;> simp [hl,hr,ne,ne.symm]

private theorem first_arithmetic (a b x y : ℕ) :
    (if a = 0 ∧ b = 0 then 2*x*y else 0) +
      (a - 1 + b).choose (a-1) * y * (if a = 0 then 0 else 2*x) +
      (a + (b-1)).choose a * x * (if b = 0 then 0 else 2*y) =
    2 * ((a+b).choose a * x * y) := by
  cases a <;> cases b
  · simp [Nat.mul_assoc]
  · simp
    ring
  · simp
    ring
  · rename_i a b
    have h : (a.succ + b.succ).choose a.succ =
        (a + b.succ).choose a + (a.succ+b).choose a.succ := by
      rw [show a.succ + b.succ = (a + b.succ).succ by omega, Nat.choose_succ_succ,
        show a.succ + b = a + b.succ by omega]
    rw [h]
    simp
    ring

private theorem sum_atRoot_pending {l r : Tree} (h : l.mask < r.mask) (F : Finset Tree) :
    ∑ p ∈ F.offDiag, atRoot l r p =
      if pending F l = 0 ∧ pending F r = 0 then 2 * ways F l * ways F r else 0 := by
  rw [sum_atRoot h]
  by_cases hl : pending F l = 0
  · by_cases hr : pending F r = 0
    · rw [ways_zero hl, ways_zero hr]
      by_cases lx : l ∈ F <;> by_cases rx : r ∈ F <;> simp [lx,rx,hl,hr]
    · have rn : r ∉ F := fun h => hr (pending_done h)
      simp [rn,hr]
  · have ln : l ∉ F := fun h => hl (pending_done h)
    simp [ln,hl]

/-- Partition the rankings by their first merger. The two orientations
give the same merger and have equal Kingman probability. -/
theorem sum_after {F : Finset Tree} {t : Tree} {m : ℕ} (hf : Forest F) (ht : t.On m) :
    ∑ p ∈ F.offDiag, after F t p = if pending F t = 0 then 0 else 2 * ways F t := by
  induction ht with
  | leaf i =>
    rw [pending, ite_eq_left rfl]
    apply Finset.sum_eq_zero
    rintro ⟨x,y⟩ _
    simp only [after, Tree.nodes, Finset.mem_singleton]
    unfold orderedJoin
    split <;> simp
  | @join m a b l r order hd hu hl hr il ir =>
    by_cases h : l.join r ∈ F
    · rw [pending_done h, ite_eq_left rfl]
      apply Finset.sum_eq_zero
      rintro ⟨x,y⟩ hp
      exact ite_eq_right (fun h' => hf.unfinished hp h' h)
    have ht := Tree.On.join order hd hu hl hr
    have ho : l.mask < r.mask := by rwa [hl.mask_eq, hr.mask_eq]
    rw [Finset.sum_congr rfl (fun _ hp => after_join hf hp ht),
      Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      il, ir, sum_atRoot_pending ho, pending, ite_eq_right h, ways, ite_eq_right h,
      ite_eq_right (Nat.succ_ne_zero _)]
    exact first_arithmetic _ _ _ _

theorem sum_completions {F : Finset Tree} {t : Tree} {m : ℕ}
    (hf : Forest F) (ht : t.On m) (hc : 2 ≤ F.card) :
    ∑ p ∈ F.offDiag, completions (step F p.1 p.2) t = 2 * completions F t := by
  by_cases h : F ⊆ t.nodes
  · have hpos : pending F t ≠ 0 := by
      intro hz
      have hs : F ⊆ {t} := by
        intro u hu
        apply Finset.mem_singleton.mpr
        cases t with
        | leaf i => exact Finset.mem_singleton.mp (h hu)
        | join l r =>
          by_cases h₁ : l.join r ∈ F
          · exact hf.incomparable hu h₁ (h hu)
          simp [pending,h₁] at hz
      have := Finset.card_le_card hs
      rw [Finset.card_singleton] at this
      omega
    rw [completions, ite_eq_left h, ← ite_eq_right (t := 0) (e := 2 * ways F t) hpos, ← sum_after hf ht]
    apply Finset.sum_congr rfl
    intro p _
    simp only [after, completions, step_subset, h, true_and]
  · simp only [completions, step_subset, h, false_and, ite_false, Finset.sum_const_zero, mul_zero]

end LocusQuartets.Root
