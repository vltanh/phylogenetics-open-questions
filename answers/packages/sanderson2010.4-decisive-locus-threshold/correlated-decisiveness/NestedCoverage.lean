module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Sharp four-way decisiveness law for persistent taxon discovery.
    A color map onto Fin 4 represents a partition into four nonempty classes.
    We use the four-way partition criterion of Steel and Sanderson. -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace NestedCoverage

/-- Every partition into four nonempty classes is crossed by some observed locus.
    Loci are numbered 0 through m inclusive. -/
def Decisive {n : ℕ} (panel : ℕ → Fin n → Prop) (m : ℕ) : Prop :=
  ∀ color : Fin n → Fin 4, Function.Surjective color →
    ∃ i ≤ m, ∀ c, ∃ x, panel i x ∧ color x = c

/-- Every particular taxon can be a singleton class of a four-way partition. -/
private theorem singleton_color {n : ℕ} (hn : 4 ≤ n) (x : Fin n) :
    ∃ color : Fin n → Fin 4, Function.Surjective color ∧
      ∀ y, color y = 0 ↔ y = x := by
  let zero : Fin n := ⟨0, by omega⟩
  let base : Fin n → Fin 4 := fun y => ⟨min y.val 3, by omega⟩
  have onto : Function.Surjective base := by
    intro c
    exact ⟨⟨c.val, by omega⟩, Fin.ext (by simp [base]; omega)⟩
  have fiber (y : Fin n) : base y = 0 ↔ y = zero := by
    simp only [Fin.ext_iff, base, zero, Fin.val_zero]
    omega
  refine ⟨base ∘ Equiv.swap x zero, onto.comp (Equiv.swap x zero).surjective, ?_⟩
  intro y
  rw [Function.comp_apply, fiber]
  constructor
  · intro h
    exact (Equiv.swap x zero).injective (h.trans (Equiv.swap_apply_left x zero).symm)
  · intro h
    rw [h, Equiv.swap_apply_left]

theorem decisive_iff_complete {n : ℕ} (hn : 4 ≤ n) (panel : ℕ → Fin n → Prop)
    (nested : ∀ i j, i ≤ j → ∀ x, panel i x → panel j x) (m : ℕ) :
    Decisive panel m ↔ ∀ x, panel m x := by
  constructor
  · intro success x
    obtain ⟨color, hcolor, hfiber⟩ := singleton_color hn x
    obtain ⟨i, hi, hcross⟩ := success color hcolor
    obtain ⟨y, hy, hz⟩ := hcross 0
    obtain rfl := (hfiber y).1 hz
    exact nested i m hi y hy
  · intro full color hcolor
    refine ⟨m, le_rfl, fun c => ?_⟩
    obtain ⟨x, hx⟩ := hcolor c
    exact ⟨x, full x, hx⟩

/-- A history consists of a first-discovery time for each taxon, followed by
    permanent observation. The probability law over taxa is a product. -/
noncomputable def successProb (n m : ℕ) (μ : Measure ℕ) : ℝ :=
  ((Measure.pi (fun _ : Fin n => μ))
    {t : Fin n → ℕ | Decisive (fun i x => t x ≤ i) m}).toReal

theorem exact_success (n m : ℕ) (hn : 4 ≤ n) (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    successProb n m μ = (μ.real (Set.Iic m)) ^ n := by
  have event : {t : Fin n → ℕ | Decisive (fun i x => t x ≤ i) m} =
      Set.univ.pi (fun _ : Fin n => Set.Iic m) := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Iic]
    exact decisive_iff_complete hn _ (fun _ _ hij _ hx => hx.trans hij) m
  rw [successProb, event, Measure.pi_pi]
  simp [measureReal_def]

/-- The central asymptotic law, directly for the probability of crossing
    every four-way partition. Distributions and stopping horizons may vary with n. -/
theorem critical_window (m : ℕ → ℕ) (μ : ℕ → Measure ℕ)
    [∀ n, IsProbabilityMeasure (μ n)] (lam : ℝ)
    (h : Tendsto (fun n : ℕ => (n : ℝ) * (1 - (μ n).real (Set.Iic (m n))))
      atTop (𝓝 lam)) :
    Tendsto (fun n => successProb n (m n) (μ n)) atTop (𝓝 (Real.exp (-lam))) := by
  have harg : Tendsto (fun n : ℕ => (n : ℝ) * (- (1 - (μ n).real (Set.Iic (m n)))))
      atTop (𝓝 (-lam)) := by
    convert h.neg using 1
    funext n
    ring
  apply (Real.tendsto_one_add_pow_exp_of_tendsto harg).congr'
  filter_upwards [eventually_ge_atTop 4] with n hn
  simp [exact_success n (m n) hn]

/-- On the lower side of the sampling window the failure probability tends to one. -/
theorem subcritical (m : ℕ → ℕ) (μ : ℕ → Measure ℕ)
    [∀ n, IsProbabilityMeasure (μ n)]
    (h : Tendsto (fun n : ℕ => (n : ℝ) * (1 - (μ n).real (Set.Iic (m n))))
      atTop atTop) :
    Tendsto (fun n => successProb n (m n) (μ n)) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp h)
  · filter_upwards [eventually_ge_atTop 4] with n hn
    rw [exact_success n (m n) hn]
    positivity
  · filter_upwards [eventually_ge_atTop 4] with n hn
    rw [exact_success n (m n) hn]
    let F := (μ n).real (Set.Iic (m n))
    change F ^ n ≤ Real.exp (-((n : ℝ) * (1 - F)))
    calc
      F ^ n ≤ (Real.exp (F - 1)) ^ n := by
        apply pow_le_pow_left₀ (measureReal_nonneg : 0 ≤ F)
        simpa using Real.add_one_le_exp (F - 1)
      _ = Real.exp (-((n : ℝ) * (1 - F))) := by
        rw [← Real.exp_natCast_mul]
        congr 1
        ring

/-- In the integrated-discovery-hazard coordinate the critical curve
    is exp(-exp(-t)). The expected number of unseen taxa is derived here. -/
theorem hazard_window (m : ℕ → ℕ) (μ : ℕ → Measure ℕ)
    [∀ n, IsProbabilityMeasure (μ n)] (A : ℕ → ℝ) (t : ℝ)
    (miss : ∀ n, 1 - (μ n).real (Set.Iic (m n)) = Real.exp (-A n))
    (h : Tendsto (fun n : ℕ => A n - Real.log (n : ℝ)) atTop (𝓝 t)) :
    Tendsto (fun n => successProb n (m n) (μ n)) atTop
      (𝓝 (Real.exp (-Real.exp (-t)))) := by
  apply critical_window
  apply ((Real.continuous_exp.tendsto _).comp h.neg).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  change Real.exp (-(A n - Real.log (n : ℝ))) = _
  rw [miss, neg_sub, Real.exp_sub, Real.exp_log (by exact_mod_cast hn), Real.exp_neg]
  ring

end NestedCoverage
