module
public import NJst
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace NJst
open Finset

/-- Distances on four marked leaves use the full graph lengths of the limbs
and the bridge, including vertices adjacent to unmarked subtrees. -/
theorem signed_bridge_values {W : Type*} {D : W→W→ℝ} {w : ℝ} (q : Isolates D w)
    (sym : ∀x y,D x y=D y x)
    (ad : D q.a q.e=q.la+w+q.le) (bc : D q.b q.c=q.lb+w+q.lc) :
    contrast D q.a q.b q.c q.e=w ∧ contrast D q.a q.c q.b q.e= -w ∧
      contrast D q.a q.e q.b q.c= -w ∧ contrast D q.a q.c q.e q.b=0 := by
  refine ⟨q.contrast_eq,?_,?_,?_⟩
  · simp [contrast,q.ac,q.be,q.ab,q.ce]; ring
  · simp [contrast,ad,bc,q.ab,sym q.e q.c,q.ce]; ring
  · simp [contrast,ad,bc,sym q.c q.b,sym q.e q.b,q.be,q.ac]; ring

/-- Sum over the possible bridge lengths. Conditional exchangeability in
Sun (4.3.3–4) says late concordant and discordant masses match in each bin. -/
theorem bridge_contrast_gap {S : Type*} [Fintype S] (bridge early latePlus lateMinus : S→ℝ)
    (unit : ∀i,1≤bridge i) (pos : ∀i,0≤early i) (pairing : ∀i,latePlus i=lateMinus i)
    {g : ℝ} (mass : g≤∑i,early i) :
    g≤∑i,bridge i*(early i+latePlus i-lateMinus i) := by
  apply mass.trans
  apply sum_le_sum; intro i _
  rw [pairing i]; simp
  nlinarith [mul_nonneg (sub_nonneg.mpr (unit i)) (pos i)]

end NJst
