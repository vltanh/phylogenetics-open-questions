import CaterpillarDistance.Chain

/-! All sorted refinements of one physical caterpillar profile are joined by
actual adjacent equal-time facets.  A lexicographic descent sorts the current
order by its positions in the target order.  Every inversion has equal physical
height because both leaf orders are weakly increasing. -/

noncomputable section

namespace CaterpillarDistance

theorem fine_eq_of_relative_monotone {n : ℕ} (o p : FineOrder n)
    (hmono : Monotone (p.symm ∘ o)) : o = p := by
  have heq := Tuple.unique_monotone (f := fun i : Fin (n + 2) => i)
    (σ := o.trans p.symm) (τ := Equiv.refl _) hmono monotone_id
  apply Equiv.ext
  intro i
  apply p.symm.injective
  simpa only [Function.comp_apply, Equiv.trans_apply, Equiv.refl_apply,
    Equiv.symm_apply_apply] using congrFun heq i

/-- One tied adjacent leaf swap has zero cost; at the bottom it is the very
same unoriented cherry, and elsewhere it is one concrete ranked NNI facet. -/
theorem zero_adjacent_tie {n : ℕ} (h : Profile (Fin (n + 2)))
    (o : FineOrder n) (ho : InFine o h) (r : Fin (n + 1))
    (htie : h.height (o r.castSucc) = h.height (o r.succ)) :
    ∃ w : TimeTreeLimit.Walk CatAdj
      (catOfOrder o, fineClocks o h)
      (catOfOrder (swapFineOrder o r.castSucc r.succ),
        fineClocks (swapFineOrder o r.castSucc r.succ) h),
      TimeTreeLimit.walkCost TimeTreeLimit.l1 w = 0 := by
  have hs := equal_height_swap_inFine o h r.castSucc r.succ ho htie
  have hc := equal_profile_sorted_clocks h o
    (swapFineOrder o r.castSucc r.succ) ho hs
  rw [← hc]
  have hu := fineClocks_cone o h ho
  by_cases hr : r = 0
  · subst r
    have hbottom : catOfOrder (swapFineOrder o (0 : Fin (n + 1)).castSucc
        (0 : Fin (n + 1)).succ) = catOfOrder o := cat_bottom_swap o
    rw [hbottom]
    exact ⟨.nil (catOfOrder o) (fineClocks o h) hu, rfl⟩
  · have hpos : 0 < r.val := by
      have hne : r.val ≠ 0 := fun hv => hr (Fin.ext hv)
      omega
    exact ⟨.facet (catOfOrder o)
      (catOfOrder (swapFineOrder o r.castSucc r.succ))
      (rankSwapSlot r hpos) (fineClocks o h) hu
      (adjacent_tie_clock o h r hpos htie) (cat_adjacent_swap o r hpos)
      (.nil _ _ hu), rfl⟩

/-- The fiber of a physical profile is connected by a finite zero-cost gallery
of actual adjacent ranked-caterpillar NNI facets.  No gallery-connectivity
assumption is used. -/
theorem zero_tie_gallery {n : ℕ} (h : Profile (Fin (n + 2)))
    (o p : FineOrder n) (ho : InFine o h) (hp : InFine p h) :
    ∃ w : TimeTreeLimit.Walk CatAdj
      (catOfOrder o, fineClocks o h) (catOfOrder p, fineClocks p h),
      TimeTreeLimit.walkCost TimeTreeLimit.l1 w = 0 := by
  classical
  let rank : FineOrder n → Lex (Fin (n + 2) → Fin (n + 2)) :=
    fun q => toLex (p.symm ∘ q)
  letI : Preorder (FineOrder n) := Preorder.lift rank
  have wf : WellFounded ((· < ·) : FineOrder n → FineOrder n → Prop) :=
    inferInstance
  have allOrders : ∀ q : FineOrder n, InFine q h →
      ∃ w : TimeTreeLimit.Walk CatAdj
        (catOfOrder q, fineClocks q h) (catOfOrder p, fineClocks p h),
        TimeTreeLimit.walkCost TimeTreeLimit.l1 w = 0 := by
    intro q
    refine wf.induction (C := fun q => InFine q h →
      ∃ w : TimeTreeLimit.Walk CatAdj
        (catOfOrder q, fineClocks q h) (catOfOrder p, fineClocks p h),
        TimeTreeLimit.walkCost TimeTreeLimit.l1 w = 0) q ?_
    intro q ih hq
    by_cases hmono : Monotone (p.symm ∘ q)
    · have heq := fine_eq_of_relative_monotone q p hmono
      subst q
      exact ⟨.nil _ _ (fineClocks_cone p h hp), rfl⟩
    · have hbad : ∃ r : Fin (n + 1),
          p.symm (q r.succ) < p.symm (q r.castSucc) := by
        by_contra hn
        push_neg at hn
        apply hmono
        exact Fin.monotone_iff_le_succ.mpr hn
      obtain ⟨r, hr⟩ := hbad
      have hidx : r.castSucc ≤ r.succ := by
        change r.val ≤ r.val + 1
        omega
      have hheight : h.height (q r.castSucc) = h.height (q r.succ) := by
        apply le_antisymm (hq hidx)
        simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hp hr.le
      have hs : InFine (swapFineOrder q r.castSucc r.succ) h :=
        equal_height_swap_inFine q h r.castSucc r.succ hq hheight
      have hless : swapFineOrder q r.castSucc r.succ < q := by
        change toLex (p.symm ∘ swapFineOrder q r.castSucc r.succ) <
          toLex (p.symm ∘ q)
        exact Pi.lex_desc (f := p.symm ∘ q) hidx hr
      obtain ⟨tail, htail⟩ := ih (swapFineOrder q r.castSucc r.succ) hless hs
      obtain ⟨first, hfirst⟩ := zero_adjacent_tie h q hq r hheight
      exact ⟨TimeTreeLimit.appendWalk first tail, by
        rw [TimeTreeLimit.appendWalk_cost, hfirst, htail, add_zero]⟩
  exact allOrders o ho

end CaterpillarDistance

end
