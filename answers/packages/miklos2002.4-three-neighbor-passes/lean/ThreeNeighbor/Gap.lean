module

public import ThreeNeighbor.Path

@[expose] public section

set_option autoImplicit false

namespace ThreeNeighbor

open PairStep

private theorem gap_step_reverse (e : BranchTable) (hs : e.survival < 1)
    (x y : PairStep) (hx : x ≠ matchCell) (hy : y ≠ matchCell) :
    pairStep e x y = pairStep e (mirror y) (mirror x) := by
  have h : 1 - e.survival ≠ 0 := (sub_pos.mpr hs).ne'
  cases x <;> cases y <;> simp_all [pairStep, BranchTable.nextBirth, BranchTable.birth,
    BranchTable.stopAfterDeletion, mirror] <;> field_simp [h]

private theorem transition_append (e : BranchTable) (prev : PairStep) (g rest : List PairStep) :
    transitionProduct e prev (g ++ rest) =
      transitionProduct e prev g * transitionProduct e (g.getLastD prev) rest := by
  induction g generalizing prev with
  | nil => simp [transitionProduct]
  | cons x g ih => simp only [List.cons_append, transitionProduct, List.getLastD_cons, ih, mul_assoc]

private theorem last_append_single (g : List PairStep) (prev x : PairStep) :
    (g ++ [x]).getLastD prev = x := by
  induction g generalizing prev with
  | nil => rfl
  | cons a g ih => simpa only [List.cons_append, List.getLastD_cons] using ih a

private theorem reverse_internal (e : BranchTable) (hs : e.survival < 1)
    (x y : PairStep) (hx : x ≠ matchCell) (hy : y ≠ matchCell)
    (middle : List PairStep) (hm : matchCell ∉ middle) :
    transitionProduct e x (middle ++ [y]) =
      transitionProduct e (mirror y) (middle.reverse.map mirror ++ [mirror x]) := by
  induction middle generalizing x with
  | nil => simpa [transitionProduct] using gap_step_reverse e hs x y hx hy
  | cons a rest ih =>
    have ha : a ≠ matchCell := fun h => hm (by simp [h])
    have hr : matchCell ∉ rest := fun h => hm (List.mem_cons_of_mem _ h)
    rw [List.cons_append, transitionProduct, ih a ha hr]
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
    rw [transition_append e (mirror y) (rest.reverse.map mirror ++ [mirror a]) [mirror x],
      last_append_single,
      show transitionProduct e (mirror a) [mirror x] = pairStep e (mirror a) (mirror x) from mul_one _,
      ← gap_step_reverse e hs x a hx ha, mul_comm]

private theorem gap_entrance (e : BranchTable) (hs : e.survival < 1)
    (x : PairStep) (hx : x ≠ matchCell) :
    pairStep e matchCell x =
      e.rho * (1 - e.survival) * (1 - e.nextBirth (mirror x)) := by
  have h : 1 - e.survival ≠ 0 := (sub_pos.mpr hs).ne'
  cases x <;> simp_all [pairStep, BranchTable.nextBirth, BranchTable.birth,
    BranchTable.stopAfterDeletion, mirror] <;> field_simp [h]

theorem ordered_gap_balance (e : BranchTable) (gap : List PairStep) (hs : e.survival < 1)
    (hgap : matchCell ∉ gap) : gapWeight e gap = gapWeight e (gap.reverse.map mirror) := by
  cases gap with
  | nil => rfl
  | cons x rest =>
    have hx : x ≠ matchCell := fun h => hgap (by simp [h])
    induction rest using List.reverseRecOn with
    | nil =>
      have hmx : mirror x ≠ matchCell := by cases x <;> simp_all [mirror]
      simp only [gapWeight, List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons,
        List.map_nil, transitionProduct, mul_one, List.getLastD_cons, List.getLastD_nil]
      rw [gap_entrance e hs x hx, gap_entrance e hs (mirror x) hmx]
      cases x <;> simp_all [mirror] <;> ring
    | append_singleton g y =>
      have hy : y ≠ matchCell := fun h => hgap (by simp [h])
      have hmy : mirror y ≠ matchCell := by cases y <;> simp_all [mirror]
      have hg : matchCell ∉ g := fun h => hgap (by simp [h])
      have hreverse : ((x :: (g ++ [y])).reverse.map mirror) =
          mirror y :: (g.reverse.map mirror ++ [mirror x]) := by
        simp [List.reverse_cons, List.reverse_append]
      rw [hreverse]
      simp only [gapWeight, transitionProduct, List.getLastD_cons, last_append_single]
      rw [reverse_internal e hs x y hx hy g hg, gap_entrance e hs x hx, gap_entrance e hs (mirror y) hmy]
      have hyy : mirror (mirror y) = y := by cases y <;> rfl
      rw [hyy]
      ring

end ThreeNeighbor
