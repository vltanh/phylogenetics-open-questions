module

public import LocusQuartets.TrialPhase

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Coupling

open Root
open Species (ReportLaw)

/-- A probability law on three split counts at a fixed proposal count. -/
structure Ballot (k : ℕ) (L : (Vector → ℝ) → ℝ) : Prop where
  law : Discrete L
  total : L 1 = 1
  support : ∀ F, (∀ x, Counts k x → F x = 0) → L F = 0

namespace Ballot

variable {k : ℕ} {L N : (Vector → ℝ) → ℝ} (h : Ballot k L)

theorem pure {v : Vector} (hc : Counts k v) : Ballot k (fun F => F v) :=
  ⟨Discrete.point _,rfl,fun _ hf => hf v hc⟩

theorem empty (k : ℕ) : Ballot k (fun F => F 0) := pure (zero_counts k)

theorem uniform : Ballot 0 star := by
  refine ⟨star_law,by norm_num [star],fun F hf => ?_⟩
  simp [star,fun i => hf _ (centered_counts i)]

include h

theorem mix (g : Ballot k N) {x : ℝ} (hl : 0 ≤ x) (hu : x ≤ 1) :
    Ballot k (fun F => x * L F + (1-x) * N F) :=
  ⟨(h.law.scale hl).add (g.law.scale (sub_nonneg.mpr hu)),by simp [h.total,g.total],
    fun F hf => by simp only [h.support F hf,g.support F hf,mul_zero,add_zero]⟩

theorem guard (g : Ballot k N) {c y : ℝ} (hc : 0 ≤ c) (hy : 0 ≤ y) :
    Ballot k (fun F => guardClock c y (L F) (N F)) :=
  h.mix g (Real.exp_nonneg _)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) hy))

theorem draw : ∃ d : Species.Draw Vector, ∀ F, d.mean F = L F := by
  obtain ⟨d,hd⟩ := h.law.2
  exact ⟨d,fun F => by simpa only [h.total,one_mul] using (hd F).symm⟩

theorem congr {F G : Vector → ℝ} (he : ∀ x, Counts k x → F x = G x) : L F = L G := by
  obtain ⟨d,hd⟩ := h.draw
  rw [← hd,← hd,← sub_eq_zero,← Species.Draw.mean_sub,hd]
  exact h.support _ (fun x hx => sub_eq_zero.mpr (he _ hx))

theorem report (i j : Split) : ReportLaw k (fun f => L (compare i j f)) := by
  obtain ⟨d,hd⟩ := h.draw
  let r (x : Vector) := ReportLaw.representative k (x i - x j)
  refine (ReportLaw.mix d.prob d.nonneg d.total
    (fun a f => f (r (d.value a)).diff) (fun a => ReportLaw.point _)).congr ?_
  intro f
  change d.mean (fun x => f (r x).diff) = _
  rw [hd]
  apply h.congr
  intro x hx
  obtain ⟨u,hu,eu⟩ := hx i
  obtain ⟨v,hv,ev⟩ := hx j
  let a : Report k := ⟨⟨u,Nat.lt_succ_of_le hu⟩,⟨v,Nat.lt_succ_of_le hv⟩,0⟩
  have ha : x i - x j = a.diff := by rw [eu,ev]; rfl
  simp only [compare,r,ha,ReportLaw.representative_diff]

end Ballot

end LocusQuartets.Coupling
