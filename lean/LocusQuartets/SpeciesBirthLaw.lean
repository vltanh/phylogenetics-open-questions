module

public import LocusQuartets.SpeciesBirthFirst

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Species

open MeasureTheory

/-- Test integrals of a score difference with a finite report law. -/
def ReportLaw (k : ℕ) (r : (ℝ → ℝ) → ℝ) : Prop := ∃ b : Menu k, ∀ F, b.run F = r F

namespace ReportLaw

variable {k : ℕ} {r s t : (ℝ → ℝ) → ℝ}

theorem congr (hr : ReportLaw k r) (h : ∀ F, r F = s F) : ReportLaw k s :=
  funext h ▸ hr

theorem point (x : Report k) : ReportLaw k (fun F => F x.diff) :=
  ⟨x.pure,x.pure_run⟩

theorem choose {p : ℝ} (h : 0 ≤ p) (h' : p ≤ 1) (hr : ReportLaw k r) (hs : ReportLaw k s) :
    ReportLaw k (fun F => p * r F + (1-p) * s F) := by
  obtain ⟨a,ha⟩ := hr
  obtain ⟨b,hb⟩ := hs
  refine ⟨⟨fun x => p * a.mass x + (1-p) * b.mass x,fun x =>
    add_nonneg (mul_nonneg h (a.nonneg x)) (mul_nonneg (sub_nonneg.mpr h') (b.nonneg x)),?_⟩,?_⟩
  · rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,a.total,b.total]
    ring
  intro F
  simp only [← ha,← hb,Menu.run,add_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]

theorem equal (hr : ReportLaw k r) (hs : ReportLaw k s) (ht : ReportLaw k t) :
    ReportLaw k (fun F => (r F + s F + t F)/3) := by
  apply (choose (p := 1/3) (by norm_num) (by norm_num) hr
    (choose (p := 1/2) (by norm_num) (by norm_num) hs ht)).congr
  intro F
  ring

theorem mix {ι : Type*} [Fintype ι] (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (g : ι → (ℝ → ℝ) → ℝ) (hg : ∀ i, ReportLaw k (g i)) :
    ReportLaw k (fun F => ∑ i, p i * g i F) := by
  choose q hq using hg
  refine ⟨⟨fun x => ∑ i, p i * (q i).mass x,fun x => Finset.sum_nonneg
    (fun i _ => mul_nonneg (hp i) ((q i).nonneg x)),?_⟩,?_⟩
  · rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,Menu.total,mul_one,hs]
  · intro F
    simp only [← hq,Menu.run,Finset.sum_mul,Finset.mul_sum,mul_assoc]
    rw [Finset.sum_comm]

theorem cycle (b : Menu k) : ReportLaw k b.cycle := by
  let g := fun r : Report k => fun F : ℝ → ℝ =>
    (F ((r.xy.val:ℝ)-r.xz.val) + F ((r.xz.val:ℝ)-r.xw.val) +
      F ((r.xw.val:ℝ)-r.xy.val)) / 3
  have hg (r : Report k) : ReportLaw k (g r) :=
    equal (point r) (point ⟨r.xz,r.xw,r.xy⟩) (point ⟨r.xw,r.xy,r.xz⟩)
  apply (mix b.mass b.nonneg b.total g hg).congr
  intro F
  simp only [g,Menu.cycle,← mul_div_assoc]

/-- Encode a difference by a representative of its finite fiber. -/
def representative (k : ℕ) (x : ℝ) : Report k := by
  classical
  exact if h : ∃ r : Report k, r.diff = x then h.choose else ⟨0,0,0⟩

theorem representative_diff (r : Report k) : (representative k r.diff).diff = r.diff := by
  let h : ∃ s : Report k, s.diff = r.diff := ⟨r,rfl⟩
  unfold representative
  rw [dite_eq_left h]
  exact h.choose_spec

def atom (r : Report k) (x : ℝ) : ℝ := if representative k x = r then 1 else 0

theorem atom_positive (hr : ReportLaw k r) (x : Report k) : 0 ≤ r (atom x) := by
  obtain ⟨a,ha⟩ := hr
  rw [← ha,Menu.run]
  exact Finset.sum_nonneg fun y _ => mul_nonneg (a.nonneg _) (by unfold atom; split <;> simp)

theorem interpolate (hr : ReportLaw k r) (F : ℝ → ℝ) :
    ∑ x : Report k, r (atom x) * F x.diff = r F := by
  obtain ⟨a,ha⟩ := hr
  simp only [← ha,Menu.run,Finset.sum_mul,atom,mul_assoc]
  rw [Finset.sum_comm]
  simp [ite_mul,representative_diff]

theorem normalized (hr : ReportLaw k r) : r 1 = 1 := by
  obtain ⟨a,ha⟩ := hr
  rw [← ha,Menu.one]

/-- Arbitrary time and history mixtures of finite report laws still
give a law on the same finite support. -/
theorem integrate {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (g : ℝ → (ℝ → ℝ) → ℝ) (hg : ∀ x, ReportLaw k (g x))
    (hi : ∀ F, Integrable (fun x => g x F) μ) :
    ReportLaw k (fun F => ∫ x, g x F ∂μ) := by
  let p := fun r : Report k => ∫ x, g x (atom r) ∂μ
  have he (F : ℝ → ℝ) : ∑ r : Report k, p r * F r.diff = ∫ x, g x F ∂μ := by
    simp only [p,← integral_mul_const]
    rw [← integral_finsetSum _ (f := fun r x => g x (atom r) * F r.diff)
      (fun r _ => (hi _).mul_const _)]
    simp only [interpolate (hg _) F]
  have hp : ∑ r, p r = 1 := by simpa [normalized (hg _)] using he 1
  exact ⟨⟨p,fun r => integral_nonneg (fun x => atom_positive (hg x) r),hp⟩,he⟩

end ReportLaw

variable {α : Type*} [DecidableEq α]

theorem Full.ordinary_report (B : Full α) (f : Frame α) : ReportLaw 0 (B.ordinary f) := by
  let a : Report 0 := ⟨1,0,0⟩
  let b : Report 0 := ⟨0,1,0⟩
  let c : Report 0 := ⟨0,0,1⟩
  have hp : 0 ≤ Real.exp (-B.tree.span (focus f)) := (Real.exp_pos _).le
  have hn : Real.exp (-B.tree.span (focus f)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (B.tree.length_nonneg _ _))
  have hx := ReportLaw.choose (sub_nonneg.mpr hn) (sub_le_self _ hp) (.point a)
    (ReportLaw.equal (.point a) (.point b) (.point c))
  apply hx.congr
  intro F
  rw [B.ordinary_law]
  simp [a,b,c,Report.diff,fair]

end LocusQuartets.Species
