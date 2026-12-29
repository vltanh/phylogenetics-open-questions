module
public import Polymorphism.Witness
@[expose] public noncomputable section
namespace Polymorphism
open Finset Filter Topology

def depthGap (r : Rates) (kind : Similarity) (h u v : ℝ) :=
  increment kind * r.birth * (v-u) *
    Real.exp (-r.birth*u - (r.birth + r.death 2)*(2*h-v-u))

lemma pathGap (r : Rates) (kind : Similarity) {h u v : ℝ} (hu : 0 ≤ u)
    (uv : u ≤ v) (vh : v ≤ h) {B : ℕ} (hb : 0 < B) :
    depthGap r kind h u v ≤ pathScore r kind B h v - pathScore r kind B h u := by
  let a := r.birth + r.death 2
  have small : r.birth ≤ a := le_add_of_nonneg_right (r.death_nonneg 2)
  have large : a ≤ exitBound r B := exitDom r 2 (by omega)
  have ok := stochasticStep (generatorOK r 0) (boundPos r B) (exitValid r 0)
  have stay : Real.exp (-r.birth*u) ≤ cleanTransition r 0 u (root B) (root B) :=
    holdProb (boundPos r B) hu (small.trans large) ok (rootExit r B)
  have add : r.birth*(v-u)*Real.exp (-a*(v-u)) ≤
      cleanTransition r 0 (v-u) (root B) (second hb) :=
    jumpProb (boundPos r B) (sub_nonneg.mpr uv) large ok (rootNe hb)
      ((rootExit r B).trans small) (secondExit r hb) r.birth_pos.le (birthEdge r hb).ge
  have wait : Real.exp (-a*(h-v)) ≤ cleanTransition r 0 (h-v) (second hb) (second hb) :=
    holdProb (boundPos r B) (sub_nonneg.mpr vh) large ok (secondExit r hb)
  have pos := (positiveGain kind).1.trans_le (positiveGain kind).2
  have tail := gain r kind (sub_nonneg.mpr vh) (second hb) 0 1 (by decide) (second hb)
  rw [newGain] at tail
  have last := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (Real.exp_pos _).le wait 2) pos.le).trans tail
  have nz := mul_nonneg (mul_nonneg r.birth_pos.le (sub_nonneg.mpr uv)) (Real.exp_pos (-a*(v-u))).le
  have nt := mul_nonneg (sq_nonneg (Real.exp (-a*(h-v)))) pos.le
  apply le_trans _ (pathGain r kind hu uv vh (root B) (second hb))
  apply le_trans _ (mul_le_mul stay (mul_le_mul add last nt (nz.trans add)) (mul_nonneg nz nt)
    ((Real.exp_pos _).le.trans stay))
  apply le_of_eq
  unfold depthGap
  rw [show -r.birth*u - (r.birth+r.death 2)*(2*h-v-u) =
      -r.birth*u + (-a*(v-u) + (-a*(h-v)+ -a*(h-v))) by unfold a; ring]
  simp only [Real.exp_add]
  ring

/-- The population gap retains the split depths in the holding probabilities. -/
theorem depth_gap (r : Rates) (kind : Similarity) {h u v : ℝ} (hu : 0 ≤ u)
    (uv : u ≤ v) (vh : v ≤ h) :
    depthGap r kind h u v ≤ population r kind h v - population r kind h u :=
  le_of_tendsto_of_tendsto tendsto_const_nhds
    ((pathLimit r kind (hu.trans uv) vh).sub (pathLimit r kind hu (uv.trans vh)))
    (eventually_atTop.2 ⟨1, fun _ hB => pathGap r kind hu uv vh hB⟩)

lemma uniformGap (r : Rates) (kind : Similarity) {h u v : ℝ} (hu : 0 ≤ u) (uv : u ≤ v) :
    clockGap r kind h u v ≤ depthGap r kind h u v := by
  have k := positiveGain kind
  have coeff := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right k.2 r.birth_pos.le)
    (sub_nonneg.mpr uv)
  have pos := mul_nonneg (mul_nonneg (k.1.le.trans k.2) r.birth_pos.le) (sub_nonneg.mpr uv)
  apply mul_le_mul coeff _ (Real.exp_pos _).le pos
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg (r.death_nonneg 2) hu, mul_nonneg
    (add_nonneg r.birth_pos.le (r.death_nonneg 2)) (hu.trans uv)]

end Polymorphism
