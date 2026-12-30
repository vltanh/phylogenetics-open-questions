module

public import LocusQuartets.Ties

@[expose] public noncomputable section

namespace LocusQuartets.Six

open LocusQuartets.Frame Filter Topology MeasureTheory Rates
open scoped Classical

/-- At a central length of zero, exchanging b and d interchanges the
two mixed topologies. -/
def Other (p : Rates) (agg : Bool) (j : Curve) :=
  p.Extends agg j ∧ ∀ t, 0 < t → ∀ k f,
    (j t 0 k).run f = (j t 0 k).run (fun x => f (-x))

/-- Project the score observations to true-versus-alternative frames.
The resolving branches for a quartet containing sisters have length at
least t. All other frames use the two transversal contrasts. -/
def Experiment (p : Rates) (agg : Bool) (g j : Curve) (B T : Tree)
    (t s : ℝ) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (W : ℕ → Ω → Weights Taxon) :=
  ∃ b, Marginals μ W B b (p.rate * span t s) ∧
    ∀ f, f.Shows B → if pairs.Whole f then Short agg (p.clock * span t s) (p.coal*t) (b f)
      else b f = if (cross f).Shows T then g t s else j t s

/-- The exact outcome at every positive central length in the given range. -/
def Phase (p : Rates) (agg : Bool) (g j : Curve) (B T : Tree) (q : ℝ → ℝ) (t : ℝ) :=
  ∀ s, 0 < s → s ≤ t → ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (W : ℕ → Ω → Weights Taxon), Experiment p agg g j B T t s μ W →
      (s < q t → Selects μ W (fun U => U = T)) ∧
      (q t < s → Selects μ W (fun U => U = B)) ∧
      (s = q t → Joint μ W B T → Selects μ W (fun U => U = B ∨ U = T) ∧ Half μ W B ∧ Half μ W T)

variable {p : Rates} {agg : Bool} {B T : Tree} {t s : ℝ} {g j : Curve}

def Small (p : Rates) (t s : ℝ) :=
  let z := p.rate * span t s
  let m := p.clock * span t s
  0 ≤ z ∧ z ≤ 1/32 ∧ 0 ≤ m ∧ 0 < p.coal*t ∧ p.coal*t ≤ 1 ∧
    4*(16*z*m + 97*z^2) ≤ p.coal*t

theorem small (p : Rates) : ∀ᶠ t in 𝓝[>] 0, ∀ s, 0 < s → s ≤ t → Small p t s := by
  have ha : Leading 1 (fun t => span t t) 2 := by
    simpa [span,one_add_one_eq_two] using ((Leading.time.add Leading.time).add
      ((Leading.power 3).lower (k:=1) (by decide)))
  have hz := ha.cmul p.rate
  have hm := ha.cmul p.clock
  have h₀ := ((Leading.at_zero.mp (hz.lower (k:=0) (by decide))).eventually_lt_const
    (show (0:ℝ) < 1/32 by norm_num))
  have h₁ := (Leading.time.cmul p.coal)
  have hc := (Leading.at_zero.mp (h₁.lower (k:=0) (by decide))).eventually_lt_const one_pos
  have hh := h₁.sub (((((hz.mul hm).cmul 16).add ((hz.mul hz).cmul 97)).cmul 4).lower
    (k:=1) (by decide))
  filter_upwards [time_pos,h₀,hc,hh.eventually_pos (by simpa using p.coal_pos)] with t ht hM hC he
  intro s hs hst
  have hp : 0 < span t s := by unfold span; positivity
  have hle : span t s ≤ span t t := by unfold span; linarith
  have h₁ := mul_le_mul_of_nonneg_left hle p.rate_pos.le
  have h₂ := mul_le_mul_of_nonneg_left hle p.clock_pos.le
  have h₃ := mul_pos p.rate_pos hp
  have h₄ := mul_pos p.clock_pos hp
  refine ⟨h₃.le,h₁.trans hM.le,h₄.le,mul_pos p.coal_pos ht,hC.le,?_⟩
  have h₅ := h₃.trans_le h₁
  have h₆ := h₄.trans_le h₂
  rw [sq, mul_assoc 16]
  exact le_trans (by gcongr) (sub_pos.mp he).le

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : ℕ → Ω → Weights Taxon}

theorem Experiment.comparisons (he : Experiment p agg g j B T t s μ W) (ht : Small p t s) :
    ∃ b, Marginals μ W B b (p.rate * span t s) ∧
      Six.comparisons B T (p.response g t s) (p.response j t s)
        (fun f => (b f).mean (p.rate * span t s)) := by
  obtain ⟨b,hb,h⟩ := he
  refine ⟨b,hb,?_⟩
  intro f hf
  specialize h f hf
  by_cases hw : pairs.Whole f <;> simp only [hw,ite_true,ite_false] at h ⊢
  · exact h.positive ht.1 ht.2.1 ht.2.2.1 ht.2.2.2.1 ht.2.2.2.2.1 ht.2.2.2.2.2
  · rw [h]
    split <;> rfl

theorem phase {q : ℝ → ℝ} (hb : TrueTree B) (ht : FalseTree T)
    (hc : ∀ᶠ t in 𝓝[>] 0, Crossing (p.response g) q t) (ho : Other p agg j) :
    ∀ᶠ t in 𝓝[>] 0, Phase p agg g j B T q t := by
  filter_upwards [small p, hc, ho.1.against_other ho.2] with t hs hq hj
  intro s hp hst Ω _ μ _ W he
  have hm := hs s hp hst
  obtain ⟨b,hw,hf⟩ := he.comparisons hm
  have hu := hj s hp hst
  refine ⟨fun hl => hw.choose_false hm.1 hm.2.1 hf (hq.2.2.2.1 _ hp.le hl) hu hb ht,
    fun hr => hw.choose_true hm.1 hm.2.1 hf (hq.2.2.2.2 _ hr hst) hu,?_⟩
  intro e hi
  rw [show p.response g t s = 0 by rw [e,hq.2.2.1]] at hf
  exact hw.boundary hm.1 hm.2.1 hf hu hb ht hi

theorem exact_transition (hp : p.u = 0) (hb : TrueTree B) (ht : FalseTree T)
    (hg : p.Calibrated agg g) (hj : Other p agg j) :
    ∃ q, Leading 2 q (p.threshold agg) ∧ ∀ᶠ t in 𝓝[>] 0,
      Crossing (p.response g) q t ∧ Phase p agg g j B T q t := by
  obtain ⟨q,hq,hc⟩ := hg.boundary hp
  exact ⟨q,hq,hc.and (phase hb ht hc hj)⟩

end LocusQuartets.Six
