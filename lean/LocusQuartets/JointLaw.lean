module

public import LocusQuartets.Process
public import LocusQuartets.SpeciesDraw

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Coupling

open MeasureTheory

/-- A test integral of a nonnegative measure with finite support.
The factor L 1 permits use on events of probability zero. -/
def Discrete {α : Type} (L : (α → ℝ) → ℝ) :=
  0 ≤ L 1 ∧ ∃ a : Species.Draw α, ∀ f, L f = L 1 * a.mean f

namespace Discrete

variable {α : Type} {L K : (α → ℝ) → ℝ}

def coin (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1) : Species.Draw Bool where
  space := Bool
  prob b := if b then x else 1-x
  nonneg b := by cases b <;> simp [hx,hu]
  total := by simp
  value b := b

def mix (a b : Species.Draw α) (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1) :=
  (coin x hx hu).bind fun u => if u then a else b

theorem mix_mean (a b : Species.Draw α) (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1) (f : α → ℝ) :
    (mix a b x hx hu).mean f = x*a.mean f + (1-x)*b.mean f := by
  rw [mix, Species.Draw.mean_bind]
  change (∑ u : Bool, (if u then x else 1-x) *
    (if u then a else b).mean f) = _
  simp

theorem point (v : α) : Discrete (fun f => f v) :=
  ⟨zero_le_one,Species.Draw.point v,fun f => by simp [Species.Draw.mean_point]⟩

theorem add (h : Discrete L) (g : Discrete K) : Discrete fun f => L f + K f := by
  obtain ⟨hl,a,ha⟩ := h
  obtain ⟨hk,b,hb⟩ := g
  refine ⟨add_nonneg hl hk,?_⟩
  rcases (add_nonneg hl hk).eq_or_lt with hz|hp
  · refine ⟨a,fun f => ?_⟩
    dsimp only
    rw [ha f,hb f,show L 1 = 0 by linarith,show K 1 = 0 by linarith]
    ring
  · refine ⟨mix a b (L 1 / (L 1 + K 1)) (div_nonneg hl hp.le)
      ((div_le_one hp).mpr (le_add_of_nonneg_right hk)),fun f => ?_⟩
    dsimp only
    rw [ha f,hb f,mix_mean]
    field_simp
    ring

theorem scale (h : Discrete L) {x : ℝ} (hx : 0 ≤ x) : Discrete fun f => x * L f := by
  obtain ⟨hn,a,ha⟩ := h
  exact ⟨mul_nonneg hx hn,a,fun f => by simp only [ha f,mul_assoc]⟩

theorem zero (v : α) : Discrete (fun _ : α → ℝ => 0) :=
  ⟨le_rfl,Species.Draw.point v,fun _ => (zero_mul _).symm⟩

theorem guard (h : Discrete L) (g : Discrete K) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Discrete fun f => guardClock x y (L f) (K f) :=
  (h.scale (Real.exp_nonneg _)).add (g.scale (sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx) hy))))

theorem list [Nonempty α] {β : Type} (l : List β) (p : β → ℝ) (x : β → α) (hp : ∀ i, 0 ≤ p i) :
    Discrete fun f => (l.map (fun i => p i * f (x i))).sum := by
  induction l with
  | nil => exact zero (Classical.arbitrary _)
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact ((point _).scale (hp _)).add ih

end Discrete

/-- The discrete test space contains the proposal count and the
atom of the conditional distribution for that count. -/
abbrev Space {α : Type} (d : ℕ → Species.Draw α) := Σ k, (d k).space

variable {α : Type} (d : ℕ → Species.Draw α) (z : ℝ)

/-- The inner sum is finite, even on the unbounded count space. -/
def stage [MeasurableSpace (Space d)] (k : ℕ) : Measure (Space d) :=
  ∑ i, ENNReal.ofReal (proposals z k * (d k).prob i) • Measure.dirac ⟨k,i⟩

def sample [MeasurableSpace (Space d)] : Measure (Space d) := Measure.sum (stage d z)

def readout (u : Space d) := (d u.1).value u.2

variable [MeasurableSpace (Space d)]

theorem stage_mass (hz : 0 ≤ z) (k : ℕ) : stage d z k Set.univ = ENNReal.ofReal (proposals z k) := by
  have hn (i) := mul_nonneg (proposals_nonneg hz k) ((d k).nonneg i)
  simp only [stage,sum_apply,smul_apply,smul_eq_mul,Measure.dirac_apply_of_mem
    (Set.mem_univ _), mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hn i),← Finset.mul_sum,Species.Draw.total,mul_one]

theorem probability (hz : 0 ≤ z) : IsProbabilityMeasure (sample d z) := by
  constructor
  rw [sample,Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [stage_mass d z hz]
  rw [← ENNReal.ofReal_tsum_of_nonneg (proposals_nonneg hz)
    (proposals_sum hz).summable,(proposals_sum hz).tsum_eq,ENNReal.ofReal_one]

theorem marginal [DiscreteMeasurableSpace (Space d)] (hz : 0 ≤ z) (k : ℕ)
    (X : α → ℝ) (A : Set ℝ) :
    (sample d z).real {u | u.1 = k ∧ X (readout d u) ∈ A} =
      proposals z k * (d k).mean (fun a => A.indicator (1 : ℝ → ℝ) (X a)) := by
  classical
  let V := {u : Space d | u.1 = k ∧ X (readout d u) ∈ A}
  have hm : MeasurableSet V := MeasurableSet.of_discrete
  have hzero (j : ℕ) (hne : j ≠ k) : stage d z j V = 0 := by
    simp only [stage,sum_apply,smul_apply,smul_eq_mul,
      Measure.dirac_apply' _ hm]
    simp [Set.indicator,V,hne]
  change (sample d z V).toReal = _
  rw [sample,Measure.sum_apply _ hm,tsum_eq_single k hzero]
  simp only [stage,sum_apply,smul_apply,smul_eq_mul,
    Measure.dirac_apply' _ hm,Species.Draw.mean,Finset.mul_sum]
  rw [ENNReal.toReal_sum (fun i _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by
    simp only [Set.indicator]; split <;> simp))]
  apply Finset.sum_congr rfl
  intro i _
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (mul_nonneg (proposals_nonneg hz k)
    ((d k).nonneg i))]
  simp only [Set.indicator,V,Set.mem_ofPred_eq,true_and,readout,Pi.one_apply,mul_assoc]
  split <;> simp

end LocusQuartets.Coupling
