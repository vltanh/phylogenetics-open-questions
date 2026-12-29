import UstarQuintet.Defs

namespace UstarQuintet

/-- The complement-triple inverse is valid on the entire split-mass hyperplane. -/
theorem recover_ustar (q : Data) (hq : total q = 2) :
    recoverSplits (ustar q) = q := by
  funext i
  fin_cases i <;> norm_num [recoverSplits, ustar, rows] <;>
    dsimp [total] at hq <;> linarith

theorem ustar_injective (q q' : Data) (hq : total q = 2) (hq' : total q' = 2)
    (h : ustar q = ustar q') : q = q' := by
  calc q = recoverSplits (ustar q) := (recover_ustar q hq).symm
       _ = recoverSplits (ustar q') := congrArg recoverSplits h
       _ = q' := recover_ustar q' hq'

theorem recover_lipschitz (ε : ℝ) (d d' : Data) (h : Within ε d d') :
    Within (3*ε/2) (recoverSplits d) (recoverSplits d') := by
  have h0 := abs_le.mp (h 0)
  have h1 := abs_le.mp (h 1)
  have h2 := abs_le.mp (h 2)
  have h3 := abs_le.mp (h 3)
  have h4 := abs_le.mp (h 4)
  have h5 := abs_le.mp (h 5)
  have h6 := abs_le.mp (h 6)
  have h7 := abs_le.mp (h 7)
  have h8 := abs_le.mp (h 8)
  have h9 := abs_le.mp (h 9)
  intro i
  fin_cases i <;> norm_num [recoverSplits] <;>
    apply abs_le.mpr <;> constructor <;> linarith

theorem caterpillar_total (p : Parameters) : total (caterpillar p) = 2 := by
  norm_num [total, caterpillar] <;> ring

theorem balanced_total (p : Parameters) : total (balanced p) = 2 := by
  norm_num [total, balanced] <;> ring

theorem pseudo_total (p : Parameters) : total (pseudo p) = 2 := by
  norm_num [total, pseudo] <;> ring

theorem reverse_total (q : Data) : total (reverseData q) = total q := by
  norm_num [total, reverseData] <;> ring

theorem swap_total (q : Data) : total (swapDE q) = total q := by
  norm_num [total, swapDE] <;> ring

theorem model_total (r : Root) (p : Parameters) : total (model r p) = 2 := by
  cases r <;> simp [model, reverse_total, swap_total,
    caterpillar_total, balanced_total, pseudo_total]

theorem reverse_involution (q : Data) : reverseData (reverseData q) = q := by
  funext i
  fin_cases i <;> rfl

theorem swap_involution (q : Data) : swapDE (swapDE q) = q := by
  funext i
  fin_cases i <;> rfl

set_option maxHeartbeats 2000000 in
/-- Exact distribution-level identity, also valid for signed weights of mass one. -/
theorem recover_weighted_gene_distances (w : Fin 15 → ℝ) (hw : ∑ t, w t = 1) :
    recoverSplits (weightedData w geneDistances) = weightedData w geneSplits := by
  have hw' := hw
  norm_num [Fin.sum_univ_succ] at hw'
  funext i
  fin_cases i <;>
    norm_num [recoverSplits, weightedData, geneDistances, geneSplits,
      ustar, rows, Fin.sum_univ_succ] <;> linarith

end UstarQuintet
