module

public import ThreeNeighbor.Gap

@[expose] public section

set_option autoImplicit false

namespace ThreeNeighbor

open PairStep

private def parentCount (path : List PairStep) : ℕ := (path.filter (· != insertion)).length
private def childCount (path : List PairStep) : ℕ := (path.filter (· != deletion)).length

private theorem prefix_factor {A : Type} (e : BranchTable) (pi : A → ℝ) (subst : A → A → ℝ)
    (gap tail : List PairStep) (hg : matchCell ∉ gap) (previous : PairStep) (x y : List A)
    (hx : parentCount gap ≤ x.length) (hy : childCount gap ≤ y.length) :
    pairWeightFrom e pi subst (gap ++ tail) previous x y =
      transitionProduct e previous gap * ((x.take (parentCount gap)).map pi).prod *
        ((y.take (childCount gap)).map pi).prod *
        pairWeightFrom e pi subst tail (gap.getLastD previous)
          (x.drop (parentCount gap)) (y.drop (childCount gap)) := by
  induction gap generalizing previous x y with
  | nil => simp [transitionProduct, parentCount, childCount]
  | cons step gap ih =>
    have hg' : matchCell ∉ gap := fun hm => hg (List.mem_cons_of_mem _ hm)
    cases step with
    | matchCell => exact (hg (by simp)).elim
    | deletion =>
      simp only [show parentCount (deletion :: gap) = parentCount gap + 1 from rfl,
        show childCount (deletion :: gap) = childCount gap from rfl] at hx hy ⊢
      cases x with
      | nil => simp at hx
      | cons a xs =>
        have hx' : parentCount gap ≤ xs.length := Nat.le_of_succ_le_succ hx
        simp only [List.cons_append, pairWeightFrom, transitionProduct, List.getLastD_cons,
          List.take_succ_cons, List.drop_succ_cons, List.map_cons, List.prod_cons]
        rw [ih hg' deletion xs y hx' hy]
        ring
    | insertion =>
      simp only [show parentCount (insertion :: gap) = parentCount gap from rfl,
        show childCount (insertion :: gap) = childCount gap + 1 from rfl] at hx hy ⊢
      cases y with
      | nil => simp at hy
      | cons a ys =>
        have hy' : childCount gap ≤ ys.length := Nat.le_of_succ_le_succ hy
        simp only [List.cons_append, pairWeightFrom, transitionProduct, List.getLastD_cons,
          List.take_succ_cons, List.drop_succ_cons, List.map_cons, List.prod_cons]
        rw [ih hg' insertion x ys hx hy']
        ring

private theorem counts_reverse (gap : List PairStep) :
    parentCount (gap.reverse.map mirror) = childCount gap ∧
      childCount (gap.reverse.map mirror) = parentCount gap := by
  have hIns : ((· != insertion) ∘ mirror) = fun t => t != deletion := by
    funext t
    cases t <;> rfl
  have hDel : ((· != deletion) ∘ mirror) = fun t => t != insertion := by
    funext t
    cases t <;> rfl
  simp [parentCount, childCount, List.filter_map, hIns, hDel, List.filter_reverse]

private theorem start_match {A : Type} (e : BranchTable) (pi : A → ℝ) (subst : A → A → ℝ)
    (x y : List A) (path : List PairStep) :
    pairWeight e pi subst x y path = pairWeightFrom e pi subst path matchCell x y := by
  cases path with
  | nil => cases x <;> cases y <;> simp [pairWeight, pairWeightFrom, pairStop, BranchTable.nextBirth]
  | cons step tail =>
    cases step <;> cases x <;> cases y <;>
      simp [pairWeight, pairWeightFrom, pairStep, BranchTable.nextBirth]

private theorem pair_tail_empty {A : Type} (e : BranchTable) (pi : A → ℝ) (subst : A → A → ℝ)
    (gap : List PairStep) (hg : matchCell ∉ gap) (x y : List A)
    (hxp : parentCount gap = x.length) (hyp : childCount gap = y.length) :
    pairWeightFrom e pi subst gap matchCell x y =
      gapWeight e gap * (x.map pi).prod * (y.map pi).prod * (1 - e.rho) := by
  rw [← List.append_nil gap, prefix_factor e pi subst gap [] hg matchCell x y hxp.le hyp.le]
  rw [List.take_of_length_le hxp.ge, List.take_of_length_le hyp.ge,
    List.drop_of_length_le hxp.ge, List.drop_of_length_le hyp.ge]
  simp only [List.append_nil, pairWeightFrom, pairStop, gapWeight]
  ring

private theorem pair_tail_anchor {A : Type} (e : BranchTable) (pi : A → ℝ) (subst : A → A → ℝ)
    (gap tail : List PairStep) (hg : matchCell ∉ gap) (x y : List A)
    (hx : parentCount gap ≤ x.length) (hy : childCount gap ≤ y.length)
    (a b : A) (xs ys : List A) (hxs : x.drop (parentCount gap) = a :: xs)
    (hys : y.drop (childCount gap) = b :: ys) :
    pairWeightFrom e pi subst (gap ++ matchCell :: tail) matchCell x y =
      gapWeight e gap * ((x.take (parentCount gap)).map pi).prod *
        ((y.take (childCount gap)).map pi).prod * (e.rho * e.survival) * (pi a * subst a b) *
        pairWeightFrom e pi subst tail matchCell xs ys := by
  rw [prefix_factor e pi subst gap _ hg matchCell x y hx hy, hxs, hys]
  simp only [pairWeightFrom, pairStep, gapWeight]
  ring

theorem ordered_edge_balance {A : Type} (e : BranchTable)
    (pi : A → ℝ) (subst : A → A → ℝ) (x y : List A) (path : List PairStep)
    (hs : e.survival < 1) (hpair : compatible x y path)
    (hrev : ∀ a b, pi a * subst a b = pi b * subst b a) :
    pairWeight e pi subst x y path = pairWeight e pi subst y x (dagger path) := by
  induction path using WellFounded.induction (measure List.length).wf generalizing x y with
  | h path ih =>
    rw [start_match, start_match]
    obtain ⟨gap, hg, hsplit⟩ := split_gap path
    let flipped := gap.reverse.map mirror
    have hflip : matchCell ∉ flipped := mirror_gap gap hg
    have ⟨hpx, hcy⟩ := counts_reverse gap
    change parentCount flipped = childCount gap at hpx
    change childCount flipped = parentCount gap at hcy
    have hweight : gapWeight e gap = gapWeight e flipped := ordered_gap_balance e gap hs hg
    rcases hsplit with hgap | ⟨tail, hgap⟩
    · -- The path contains no matched pair.
      change parentCount path = x.length ∧ childCount path = y.length at hpair
      rw [hgap] at hpair ⊢
      rw [dagger_gap gap hg, pair_tail_empty e pi subst gap hg x y hpair.1 hpair.2,
        pair_tail_empty e pi subst flipped hflip y x (hpx.trans hpair.2) (hcy.trans hpair.1), hweight]
      ring
    · -- Split at the first matched pair and apply the same identity to the remaining anchors.
      change parentCount path = x.length ∧ childCount path = y.length at hpair
      have hlen : tail.length < path.length := by rw [hgap]; simp; omega
      rw [hgap] at hpair
      have hxsum : parentCount gap + (parentCount tail + 1) = x.length := by
        simpa [parentCount, List.filter_append, List.filter_cons] using hpair.1
      have hysum : childCount gap + (childCount tail + 1) = y.length := by
        simpa [childCount, List.filter_append, List.filter_cons] using hpair.2
      have hx : parentCount gap ≤ x.length := by omega
      have hy : childCount gap ≤ y.length := by omega
      cases hxs : x.drop (parentCount gap) with
      | nil => have := congrArg List.length hxs; simp [List.length_drop] at this; omega
      | cons a xs =>
        cases hys : y.drop (childCount gap) with
        | nil => have := congrArg List.length hys; simp [List.length_drop] at this; omega
        | cons b ys =>
          have htail : compatible xs ys tail := by
            have hxa := congrArg List.length hxs
            have hyb := congrArg List.length hys
            simp only [List.length_drop, List.length_cons] at hxa hyb
            change parentCount tail = xs.length ∧ childCount tail = ys.length
            omega
          have hrec := ih tail hlen xs ys htail
          rw [start_match, start_match] at hrec
          rw [hgap, dagger_gap_anchor _ _ hg]
          change pairWeightFrom e pi subst (gap ++ matchCell :: tail) matchCell x y =
            pairWeightFrom e pi subst (flipped ++ matchCell :: dagger tail) matchCell y x
          rw [pair_tail_anchor e pi subst gap tail hg x y hx hy a b xs ys hxs hys,
            pair_tail_anchor e pi subst flipped (dagger tail) hflip y x
              (hpx.trans_le hy) (hcy.trans_le hx) b a ys xs
              (by rw [hpx]; exact hys) (by rw [hcy]; exact hxs),
            hrec, hrev a b, hweight, hpx, hcy]
          ring

theorem outward_center_factor {A : Type} (e : BranchTable)
    (pi : A → ℝ) (subst : A → A → ℝ) (parent center : List A) (path : List PairStep)
    (outside incident : ℝ)
    (hs : e.survival < 1) (hpair : compatible parent center path)
    (hrev : ∀ a b, pi a * subst a b = pi b * subst b a)
    (_hp : 0 < stationary e.rho pi parent) (hc : 0 < stationary e.rho pi center) :
    outside * conditional e pi subst parent center path * incident =
      (outside / stationary e.rho pi parent) *
        (stationary e.rho pi center * conditional e pi subst center parent (dagger path) *
          incident) := by
  unfold conditional
  rw [ordered_edge_balance e pi subst parent center path hs hpair hrev,
    mul_div_cancel₀ _ hc.ne']
  ring

end ThreeNeighbor
