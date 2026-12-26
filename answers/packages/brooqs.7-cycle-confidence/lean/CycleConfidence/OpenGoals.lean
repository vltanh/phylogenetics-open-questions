module

public import CycleConfidence.Defs

public section

open MeasureTheory ProbabilityTheory

namespace CycleConfidence.OpenGoals

def sparse_panel_exists {d : ℕ} (_hd : 4 ≤ d) (c : Cycle d) : Prop :=
    ∃ panel, SparsePanel c panel

def sparse_identifies {d : ℕ} (_hd : 4 ≤ d) (trueCycle proposed : Cycle d)
    (law : QuartetLaw d) (panel : Finset (Quartet d))
    (_hmodel : CycleSigns law trueCycle) (_hpanel : SparsePanel proposed panel)
    (_hproof : CorrectSigns law (RequiredTests proposed panel)) : Prop :=
    Identifies trueCycle proposed

def false_sign_anytime {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → Gene d)
    (_hx : ∀ t, Measurable (X t)) (_hi : iIndepFun X μ)
    (law : QuartetLaw d) (_hlaw : ∀ t q a, (μ {x | X t x q = a}).toReal = law q a)
    (r : Comparison d) (_hneq : r.2.1 ≠ r.2.2) (_hnull : law r.1 r.2.1 ≤ law r.1 r.2.2)
    (β : ℝ) (_hβ : 0 < β ∧ β < 1) : Prop :=
    (μ {x | ∃ n, r ∈ EverBy X x β n}).toReal ≤ β

def joint_coverage {d : ℕ} (_hd : 4 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → Gene d)
    (_hx : ∀ t, Measurable (X t)) (_hi : iIndepFun X μ)
    (law : QuartetLaw d) (_hlaw : ∀ t q a, (μ {x | X t x q = a}).toReal = law q a)
    (α : ℝ) (_hα : 0 < α ∧ α < 1) : Prop :=
    (μ {x | ∃ n, ¬ CorrectSigns law (EverBy X x (α / (6 * (d.choose 4 : ℝ))) n)}).toReal ≤ α

def sparse_confirmation {d : ℕ} (_hd : 4 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → Gene d)
    (_hx : ∀ t, Measurable (X t)) (_hi : iIndepFun X μ)
    (law : QuartetLaw d) (_hlaw : ∀ t q a, (μ {x | X t x q = a}).toReal = law q a)
    (proposed : Cycle d) (panel : Finset (Quartet d)) (_hpanel : SparsePanel proposed panel)
    (_hfalse : TreeSigns law ∨ ∃ trueCycle, CycleSigns law trueCycle ∧ ¬Identifies trueCycle proposed)
    (α : ℝ) (_hα : 0 < α ∧ α < 1) : Prop :=
    (μ {x | ∃ n, RequiredTests proposed panel ⊆ EverBy X x α n}).toReal ≤ α

def detect_gap {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → Gene d)
    (_hx : ∀ t, Measurable (X t)) (_hi : iIndepFun X μ)
    (law : QuartetLaw d) (_hlaw : ∀ t q a, (μ {x | X t x q = a}).toReal = law q a)
    (r : Comparison d) (_hneq : r.2.1 ≠ r.2.2) (β Δ : ℝ) (_hβ : 0 < β ∧ β < 1)
    (_hΔ : 0 < Δ ∧ Δ ≤ 1) (_hgap : Δ ≤ law r.1 r.2.1 - law r.1 r.2.2)
    (n : ℕ) (_hn : 16/Δ^2 * Real.log (4/(β*Δ)) ≤ n) : Prop :=
    (μ {x | r ∉ EverBy X x β n}).toReal ≤ Real.exp (-(n : ℝ)*Δ^2/32)

end CycleConfidence.OpenGoals
