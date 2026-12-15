module
public import ResetClock.Between
import Mathlib.Tactic
@[expose] public noncomputable section
namespace ResetClock
open Finset
open scoped Classical

theorem sharp {k r t z B : ℝ} {H R M c : Vec}
    (hk : 0 < k) (hh : k*r < 1) (pos : 0 < r) (hr : r < 1)
    (hH : Prob H) (hR : Prob R) (hM : Prob M) (eq : c = bounds k H R M)
    (hc : ∀ i, 0 ≤ c i) (ht : c 0 ≤ t)
    (least : ∀ i, c 0 ≤ c i) (rest : c 0 < total c)
    (wide : ∀ i : Base, i ≠ 0 → total (upperVec c z) ≤ c 0 + 3*c i)
    (base : total c - c 0 ≤ total (lowerVec (c 0) t))
    (hz : z ≤ c 0) (hL : assocMass (lowerVec (c 0) t) = B)
    (hU : assocMass (upperVec c z) = B) :
    (∃ p, Prob p ∧ Fits (k*r) r p H R M ∧ r^2 * (1-dot p p) = B) ↔
      total (lowerVec (c 0) t) ≤ r ∧ r ≤ total (upperVec c z) := by
  rw [eliminate hk hh pos hr hH hR hM, ← eq]
  constructor
  · rintro ⟨u,hu,tu,eu⟩
    rw [← tu]
    exact ⟨smallest (tu.symm ▸ pos.le) (hc 0) ht (hu 0).2 (hL.trans eu.symm).le,
      largest (fun i => (hu i).2) least rest (hU.trans eu.symm).ge⟩
  · exact fun h => between hc ht wide base hz hL.ge hU.le r h.1 h.2

theorem endpoints {c : Vec} {t z B : ℝ}
    (hL : 6 * t * (c 0 + t) = B)
    (hU : 2 * ((c 1+c 2+c 3)*z + c 1*c 2 + c 1*c 3 + c 2*c 3) = B) :
    assocMass (lowerVec (c 0) t) = B ∧ assocMass (upperVec c z) = B := by
  unfold assocMass
  rw [dot4,dot4,total4,total4]
  simp [lowerVec,upperVec]
  constructor <;> linarith

theorem dates {T k a b : ℝ} (hT : 0 < T) (hk : 0 < k) (hk' : k < 1)
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    age T k '' Set.Icc a b = Set.Icc (age T k b) (age T k a) := by
  have ctr : ContinuousOn (age T k) (Set.Icc a b) := by
    unfold age
    apply continuousOn_const.mul
    apply ContinuousOn.div
    · exact continuousOn_id.log (fun x hx => (ha.trans_le hx.1).ne')
    · exact (continuousOn_const.mul continuousOn_id).log
        (fun x hx => (mul_pos hk (ha.trans_le hx.1)).ne')
    · intro x hx
      exact (Real.log_neg (mul_pos hk (ha.trans_le hx.1))
        (by nlinarith [hx.2])).ne
  refine Set.Subset.antisymm ?_ (intermediate_value_Icc' hab ctr)
  rintro _ ⟨r,hr,rfl⟩
  constructor
  · rcases hr.2.eq_or_lt with h | h
    · exact (congrArg (age T k) h.symm).le
    · exact (time_order hT hk hk' (ha.trans_le hr.1) h hb).le
  · rcases hr.1.eq_or_lt with h | h
    · exact (congrArg (age T k) h.symm).le
    · exact (time_order hT hk hk' ha h (hr.2.trans_lt hb)).le

end ResetClock
