module

public import RootBlob.ProcessFunnel
public import RootBlob.Star

@[expose] public section

noncomputable section

namespace RootBlob.Process

variable {E : Type*} [Fintype E]

variable {g d : Weights E} [DecidableEq E]

def survive (r : E → ℝ) (a b : E) : ℝ := 1 - if a = b then r a else 0

def pairedSurvival (r : E → ℝ) : Kernel E :=
  fun a b c d => survive r a b * survive r c d

def starKernel (r : E → ℝ) : Kernel E :=
  fun a b c d => 1 / 3 - 2 / 3 * pairedSurvival r a b c d +
    1 / 3 * pairedSurvival r a c b d + 1 / 3 * pairedSurvival r a d b c

omit [Fintype E] in
theorem star_step (z : E) (r : E → ℝ) (hz : r z = 0) (s : ℝ) :
    waitIn z s (starKernel r) = starKernel (fun i => if i = z then 1 - s else r i) := by
  funext a b c d
  by_cases ha : a = z <;> by_cases hb : b = z <;>
    by_cases hc : c = z <;> by_cases hd : d = z <;>
    simp [waitIn, resolve, starKernel, pairedSurvival, survive, ha, hb, hc, hd, hz, Ne.symm] <;>
    ring

theorem star_run (t : E → ℝ) (ht : ∀ i, 0 ≤ t i) (l : List E) (hl : l.Nodup) :
    (Plan.star t ht l).run = starKernel (fun i => if i ∈ l then 1 - Real.exp (-t i) else 0) := by
  induction l with
  | nil =>
    funext a b c d
    norm_num [Plan.star, Plan.run, starKernel, pairedSurvival, survive]
  | cons z l ih =>
    rw [Plan.star, Plan.run, ih hl.of_cons, star_step z _ (by simp [hl.notMem])]
    congr 1
    funext i
    by_cases hi : i = z <;> simp [hi]

omit [DecidableEq E] in
theorem av_sub (g f h : Weights E) : av g (fun i => f i - h i) = av g f - av g h := by
  simp [av, mul_sub, Finset.sum_sub_distrib]

omit [DecidableEq E] in
theorem av_mul_left (g f : Weights E) (x : ℝ) :
    av g (fun i => x * f i) = x * av g f := by
  simp only [av, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [DecidableEq E] in
theorem av_mul_right (g f : Weights E) (x : ℝ) :
    av g (fun i => f i * x) = av g f * x := by
  simp [av, Finset.sum_mul, mul_assoc]

theorem av_survive (r : E → ℝ) (hg : IsProbability g) (hd : IsProbability d) :
    (av g fun a => av d fun b => survive r a b) = 1 - crossMoment r g d := by
  simp only [survive, av_sub, av_const hd, av_const hg]
  congr 1
  simp only [av, crossMoment, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem paired_form (r : E → ℝ) {f h : Weights E} (hf : IsProbability f)
    (hg : IsProbability g) (hh : IsProbability h) (hd : IsProbability d) :
    quartetForm (pairedSurvival r) f g h d = (1 - crossMoment r f g) * (1 - crossMoment r h d) := by
  rw [form_av]
  simp only [pairedSurvival, av_mul_left, av_mul_right, av_survive r hf hg, av_survive r hh hd]

theorem expected_star (r : E → ℝ) (hg : IsProbability g) (hd : IsProbability d) :
    quartetForm (starKernel r) g g d d = starCF r g d := by
  have h₁ : (av g fun a => av g fun b => av d fun c => av d fun e => pairedSurvival r a c b e) =
      (1 - crossMoment r g d) * (1 - crossMoment r g d) := by
    conv_lhs => arg 2; ext a; rw [av_swap g d]
    rw [← form_av, paired_form r hg hd hg hd]
  have h₂ : (av g fun a => av g fun b => av d fun c => av d fun e => pairedSurvival r a e b c) =
      (1 - crossMoment r g d) * (1 - crossMoment r g d) := by
    conv_lhs => arg 2; ext a; arg 2; ext b; rw [av_swap d d]
    exact h₁
  have hc (w : Weights E) : crossMoment r w w = selfMoment r w := by
    simp [crossMoment, selfMoment, pow_two, mul_assoc]
  rw [form_av]
  simp only [starKernel, av_add, av_sub, av_mul_left, av_const hg, av_const hd]
  rw [h₁, h₂, ← form_av, paired_form r hg hg hd hd, hc g, hc d, starCF, energy_eq]
  ring

/-- `lem:allocation` The star population recursion gives the allocation sum. -/
theorem star_allocation (t : E → ℝ) (ht : ∀ i, 0 ≤ t i) (l : List E)
    (hl : l.Nodup) (hall : ∀ i, i ∈ l) (hg : IsProbability g) (hd : IsProbability d) :
    quartetForm (Plan.star t ht l).run g g d d =
      allocationCF (fun i => 1 - Real.exp (-t i)) g d := by
  rw [star_run t ht l hl, allocationCF_eq_starCF _ _ _ hg.2 hd.2]
  simp only [hall, ↓reduceIte, expected_star _ hg hd]

/-- `lem:allocation` The formula bounds the score after exclusive funnels. -/
theorem funnel_star (p : Plan E) (t : E → ℝ) (ht : ∀ i, 0 ≤ t i)
    (l : List E) (hl : l.Nodup) (hall : ∀ i, i ∈ l)
    (hg : IsProbability g) (hd : IsProbability d) (he : p.Exclusive g d) :
    starCF (fun i => 1 - Real.exp (-t i)) (p.exitLaw g) (p.exitLaw d) ≤
      quartetForm (p.append (Plan.star t ht l)).run g g d d := by
  have h := p.funnel (Plan.star t ht l) hg hd he
  rw [star_allocation _ ht _ hl hall (p.prob_exit hg) (p.prob_exit hd),
    allocationCF_eq_starCF _ _ _ (p.prob_exit hg).2 (p.prob_exit hd).2] at h
  exact h

open MeasureTheory

/-- `cor:single` A shared star edge and symmetric exit moments give an exact linear response in the inheritance correlation. -/
theorem single_edge_average {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (g d : Ω → Weights E) (z : E) (r ρ : ℝ)
    (t : E → ℝ) (ht : ∀ i, 0 ≤ t i) (l : List E) (hl : l.Nodup) (hall : ∀ i, i ∈ l)
    (hr : ∀ i, 1 - Real.exp (-t i) = if i = z then r else 0)
    (pg : ∀ ω, IsProbability (g ω)) (pd : ∀ ω, IsProbability (d ω))
    (hg : Integrable (fun ω => g ω z ^ 2) μ) (hd : Integrable (fun ω => d ω z ^ 2) μ)
    (hc : Integrable (fun ω => g ω z * d ω z) μ)
    (eg : (∫ ω, g ω z ^ 2 ∂μ) = (1 + ρ) / 4) (ed : (∫ ω, d ω z ^ 2 ∂μ) = (1 + ρ) / 4)
    (ec : (∫ ω, g ω z * d ω z ∂μ) = 1 / 4) :
    (∫ ω, quartetForm (Plan.star t ht l).run (g ω) (g ω) (d ω) (d ω) ∂μ) =
      1 / 3 + r * ρ / 3 := by
  have he (ω : Ω) :
      quartetForm (Plan.star t ht l).run (g ω) (g ω) (d ω) (d ω) =
      1 / 3 + (2 / 3 * r) * (g ω z ^ 2 + d ω z ^ 2 - 2 * (g ω z * d ω z)) := by
    rw [star_allocation t ht l hl hall (pg ω) (pd ω),
      allocationCF_eq_starCF _ _ _ (pg ω).2 (pd ω).2]
    simp [starCF, energy, crossMoment, selfMoment, ite_mul, hr]
    ring
  have ha : Integrable (fun ω => g ω z ^ 2 + d ω z ^ 2) μ := hg.add hd
  have hs : Integrable (fun ω => g ω z ^ 2 + d ω z ^ 2 - 2 * (g ω z * d ω z)) μ :=
    ha.sub (hc.const_mul 2)
  simp only [he]
  rw [integral_add (integrable_const _) (hs.const_mul _), integral_const_mul,
    integral_sub ha (hc.const_mul _), integral_add hg hd, integral_const_mul, eg, ed, ec]
  simp
  ring

end RootBlob.Process
