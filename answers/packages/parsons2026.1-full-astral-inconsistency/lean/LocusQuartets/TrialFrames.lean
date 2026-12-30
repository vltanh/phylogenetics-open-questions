module

public import LocusQuartets.TrialReference

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Coupling

open Six Rates MeasureTheory LocusQuartets.Frame
open Root (Split)
open scoped Classical

variable (p : Rates) (agg : Bool) {t s : ℝ}

def sideFamily (p : Rates) (t : ℝ) : Family :=
  fun k => if h : 0 < t then Classical.choose ((side_law p h k).report .xy .xz)
    else abstain k

theorem side_run (ht : 0 < t) (k : ℕ) (f : ℝ → ℝ) {j : Split} (hj : j ≠ .xy) :
    (sideFamily p t k).run f = sideTrial p t k (compare .xy j f) := by
  rw [sideFamily,dite_eq_left ht,Classical.choose_spec ((side_law p ht k).report .xy .xz)]
  change sideTrial p t k (compare .xy .xz f) = _
  cases k with
  | zero =>
    rw [sideTrial,sideTrial,star_compare (by decide),star_compare hj.symm,
      centered_compare (by decide),centered_compare hj.symm]
    rfl
  | succ k => rw [sideTrial,sideTrial,zero_compare,zero_compare]

theorem side_reduced (ht : 0 < t) (m : ℝ) : Reduced agg m (p.coal*t) (sideFamily p t) := by
  refine ⟨⟨p.coal*t,le_rfl,fun f => ?_⟩,?_⟩
  · have he : Split.xz ≠ .xy := by decide
    rw [side_run p ht _ _ he,sideTrial,star_compare he.symm,centered_compare he.symm]
    simp [position,sign,guardClock]
  · refine ⟨Measure.dirac 0,inferInstance,fun _ => .symmetric (abstain 1),abstain 1,
      fun f => ⟨integrable_const _,?_⟩⟩
    rw [side_run p ht _ _ (show Split.xz ≠ .xy by decide),sideTrial,zero_compare]
    simp [Input.run,abstain_cycle,abstain_run,guard_same]

private theorem flags (q : Profile) (j : Split) (h : fits q .xy j) :
    (j = .xz ∧ ((q.x ∧ ¬q.y ∧ q.z ∧ ¬q.w) ∨ (¬q.x ∧ q.y ∧ ¬q.z ∧ q.w))) ∨
    (j = .xw ∧ ((q.x ∧ ¬q.y ∧ ¬q.z ∧ q.w) ∨ (¬q.x ∧ q.y ∧ q.z ∧ ¬q.w))) := by
  obtain ⟨x,y,z,w⟩ := q
  cases x <;> cases y <;> cases z <;> cases w <;> cases j <;>
    first | exact False.elim (absurd h (by decide)) | decide

variable {B T : Six.Tree} {f : Frame Taxon}

theorem ordered (hb : TrueTree B) (ht : FalseTree T) (hf : f.Shows B)
    (hw : ¬ pairs.Whole f) :
    key {f.x,f.y} {f.z,f.w} = (none,.xy) ∧
    key {f.x,f.z} {f.y,f.w} = (none,if (cross f).Shows T then .xz else .xw) := by
  obtain ⟨i,j,hij,he,ha,hd⟩ := transversal hb (hb.1.faces hf) hw
  have hi : i = .xy := by
    simp only [Frame.split,ite_eq_left hf] at he
    cases i <;> cases j <;> first | rfl | contradiction
  subst i
  refine ⟨ha,hd.trans (congrArg (Prod.mk none) ?_)⟩
  have hv := flags (pairs.profile f) j hij
  simp only [Pairs.profile,decide_eq_true_eq] at hv
  rcases hv with ⟨rfl,h|h⟩|⟨rfl,h|h⟩
  · rw [ite_eq_left (show (cross f).Shows T from ⟨_,ht.2,h.1,h.2.2.1,h.2.1,h.2.2.2⟩)]
  · rw [ite_eq_left (show (cross f).Shows T from
      Geometry.Topology.Displays.symm ⟨_,ht.2,h.2.1,h.2.2.2,h.1,h.2.2.1⟩)]
  · rw [ite_eq_right (fun he => no_both he ⟨_,ht.2,h.1,h.2.2.2,h.2.1,h.2.2.1⟩)]
  · rw [ite_eq_right (fun he => no_both he
      (Geometry.Topology.Displays.symm ⟨_,ht.2,h.2.1,h.2.2.1,h.1,h.2.2.2⟩))]

end LocusQuartets.Coupling
