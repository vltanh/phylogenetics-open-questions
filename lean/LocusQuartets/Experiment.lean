module

public import LocusQuartets.Profiles

@[expose] public noncomputable section

namespace LocusQuartets

open Root

namespace Rates

variable (p : Rates) (t : ℝ) (agg : Bool) (d : Continuation) (f : ℝ → ℝ)

theorem bothOrders_eq : p.bothOrders = p.hit ^ 2 := by unfold bothOrders; ring

def tail (d : Continuation) : ℝ :=
  (∑' k, proposals (p.load t) k * (d.later k).run id) -
    (proposals (p.load t) 0 * (d.later 0).run id +
     proposals (p.load t) 1 * (d.later 1).run id +
     proposals (p.load t) 2 * (d.later 2).run id)

theorem contrast_eq (v : View) (ht : 0 < t) (hs : p.load t ≤ 1/32) :
    p.contrast t agg v d =
      p.zeroRow t v d id + (p.earlyRow t agg v d id + p.middleRow t agg v d id +
        p.single t (p.fringe t) * d.fringe.run id) +
        p.doubleRow t agg v d id + p.tail t d := by
  let g := fun k => proposals (p.load t) k * (d.later k).run id
  have hg : Summable g := (proposal_tail (p.load_pos ht).le hs _
    (fun k => (d.later k).bound)).1
  let h := p.stratum t agg v d id
  have he : (fun k => h (k+3)) = (fun k => g (k+3)) := by
    funext k
    rfl
  have hh : Summable h := (summable_nat_add_iff 3).mp (he.symm ▸
    ((summable_nat_add_iff 3).mpr hg))
  change ∑' k, h k = _ + ((∑' k, g k) - _)
  rw [← hh.sum_add_tsum_nat_add 3,← hg.sum_add_tsum_nat_add 3,he]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,h,g,stratum]
  ring

end Rates

end LocusQuartets
