module

public import CasterGTR.PairIntegrable

/-!
# Estimating a common stationary law

Each leaf has the root distribution after averaging over internal states.
The first column at a fixed taxon therefore estimates the common frequencies.
Convergence of the weights on a finite pattern space suffices even when
the observations used for estimation are scored on the same alignment.
-/

@[expose] public noncomputable section

open Finset Phylogenetics Caster Wastral MeasureTheory Filter Topology

namespace CasterGTR

/-- Pointwise convergence of weights on a finite alphabet preserves the limit
of empirical averages, for every sequence of observations. -/
theorem plugIn_average {β : Type*} [Finite β] {y : ℕ → β} {f : β → ℝ} {g : ℕ → β → ℝ}
    {c : ℝ} (hf : Tendsto (fun n : ℕ => (∑ i ∈ range n, f (y i)) / n) atTop (𝓝 c))
    (hg : ∀ b, Tendsto (fun n => g n b) atTop (𝓝 (f b))) :
    Tendsto (fun n : ℕ => (∑ i ∈ range n, g n (y i)) / n) atTop (𝓝 c) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he : ∀ᶠ n in atTop, ∀ b, dist (g n b) (f b) < ε / 2 :=
    eventually_all.mpr fun b => Metric.tendsto_nhds.mp (hg b) _ (half_pos hε)
  filter_upwards [he, Metric.tendsto_nhds.mp hf _ (half_pos hε),
    eventually_gt_atTop 0] with n hn ha hn0
  refine lt_of_le_of_lt (dist_triangle _ ((∑ i ∈ range n, f (y i)) / n) _) ?_
  refine lt_of_lt_of_eq (add_lt_add_of_le_of_lt ?_ ha) (add_halves ε)
  have hp : (0 : ℝ) < n := by exact_mod_cast hn0
  rw [Real.dist_eq, ← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  apply le_trans (abs_sum_le_sum_abs _ _)
  have hb (i : ℕ) (_ : i ∈ range n) : |g n (y i) - f (y i)| ≤ ε / 2 := (hn (y i)).le
  exact (sum_le_sum hb).trans_eq (by simp [mul_comm])

variable {X α Ω : Type*} [Fintype X] [DecidableEq X] [Fintype α] [DecidableEq α]
  {π : α → ℝ}

/-- The first letter at any taxon has the common stationary distribution. -/
theorem tree_first_letter {H : Finset (Finset X)} (hH : IsHierarchy H) (len : Finset X → ℝ)
    {M : Matrix α α ℝ} (hM : IsRateMatrix M) (hr : IsReversible π M)
    (hnorm : ∑ i, π i = 1) (a : X) (i : α) :
    ∑ z : X → α × α, treePairProb H len π M z * hit (z a).1 i = π i := by
  let S : Finset X := {a}
  have hS : S.Nonempty := singleton_nonempty a
  let _ : Unique S := ⟨⟨⟨a, mem_singleton_self a⟩⟩, fun z => Subtype.ext (mem_singleton.1 z.2)⟩
  refine (cons_sum_restrict_pair hH hM (stationary hM hr) S hS (len := len)
    (fun z => hit (z default).1 i)).trans ?_
  simp_rw [treePairProb, cons_treePatternProb_unique (hH.restrict S hS)]
  refine (Fintype.sum_equiv (Equiv.funUnique S (α × α)) _
    (fun z => π z.1 * π z.2 * hit z.1 i) (fun _ => rfl)).trans ?_
  simp [Fintype.sum_prod_type, hit, ← mul_sum, hnorm]

omit [Fintype α] in
private theorem matchWeight_tendsto {p : ℕ → α → ℝ} (hπ : ∀ i, 0 < π i)
    (hp : ∀ i, Tendsto (fun n => p n i) atTop (𝓝 (π i))) (q : QuartetTree X)
    (z : X → α × α) :
    Tendsto (fun n => quartetWeight (matchWeight (p n)) q z) atTop
      (𝓝 (quartetWeight (matchWeight π) q z)) := by
  have ho (a b c d : α × α) : Tendsto (fun n => ordered (p n) a b c d)
      atTop (𝓝 (ordered π a b c d)) := by
    unfold ordered
    split
    · exact tendsto_const_nhds.div ((hp _).mul (hp _)) (mul_pos (hπ _) (hπ _)).ne'
    · exact tendsto_const_nhds
  unfold Caster.quartetWeight
  refine tendsto_const_nhds.mul (tendsto_finsetSum _ fun t _ => ?_)
  split
  · exact ((((ho _ _ _ _).add (ho _ _ _ _)).add (ho _ _ _ _)).add (ho _ _ _ _)).div_const _
  · exact tendsto_const_nhds

/-- Relative state frequencies in the first column at a fixed taxon. -/
def firstFrequency (a : X) (y : ℕ → X → α × α) (n : ℕ) (i : α) : ℝ :=
  (∑ k ∈ range n, hit (y k a).1 i) / n

variable [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSingletonClass α]
  {σ : SpeciesTree X} {ν : Measure Ω} {ρ : Ω → MSCRateField X}
  {Q : Ω → Matrix α α ℝ}

/-- Frequency estimation requires only one taxon, also when the rates and
generators vary between loci. -/
theorem firstFrequency_tendsto (σ : SpeciesTree X) (hρ : IsRateLaw ν ρ)
    (hπ : ∀ i, 0 < π i) (hnorm : ∑ i, π i = 1)
    (hQ : ∀ ω, IsRateMatrix (Q ω)) (hrev : ∀ ω, IsReversible π (Q ω))
    (hQm : ∀ i j, Measurable fun ω => Q ω i j) (a : X) :
    ∀ᵐ g ∂Measure.infinitePi (fun _ : ℕ => pairLaw σ ν ρ (fun _ => π) Q),
      ∀ i, Tendsto (fun n => firstFrequency a (fun k => (g k).2) n i) atTop (𝓝 (π i)) := by
  have hm (i : α) : Measurable (fun _ : Ω => π i) := measurable_const
  have := hρ.probability
  have := pairLaw_probability (σ := σ) (π := fun _ => π)
    hρ (fun _ => hπ) (fun _ => hnorm) hQ hrev hm hQm
  refine ae_all_iff.mpr fun i => ?_
  let μ := pairLaw σ ν ρ (fun _ => π) Q
  let f := fun z : (MSCSources X × Ω) × (X → α × α) => hit (z.2 a).1 i
  have hf : Measurable f :=
    (measurable_of_finite (fun z : X → α × α => hit (z a).1 i)).comp measurable_snd
  have hb : ∀ z, |f z| ≤ 1 := by
    intro z
    unfold f hit
    split <;> simp
  have hi : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable 1
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hb z)
  have he : ∫ z, f z ∂μ = π i := by
    have hp := pairMass_prob (π := fun _ => π) σ hρ (fun _ => hπ) (fun _ => hnorm) hQ hrev
    unfold μ pairLaw
    rw [cons_integral_bind_pattern (pairMass_measurable (π := fun _ => π) σ hρ hm hQm)
      (hp.mono fun _ h => h.1) (hp.mono fun _ h => h.2) hf hb]
    refine (integral_congr_ae (g := fun _ => π i) ?_).trans (by simp)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (cons_ae_mscGeneTree σ)] with p hp
    exact tree_first_letter hp.1.1 (mscSuLength σ (ρ p.2) (mscGeneTree σ p.1))
      (hQ p.2) (hrev p.2) hnorm a i
  rw [← he]
  exact iid_average hf hi

/-- A common stationary law may be replaced by any strongly consistent
estimate computed on the same sequence of observed patterns. Paper `thm:main`. -/
theorem pair_consistent_estimate (hσ : σ.IsBinary) (hρ : IsRateLaw ν ρ)
    (hπ : ∀ i, 0 < π i) (hnorm : ∑ i, π i = 1)
    (hQ : ∀ ω, IsRateMatrix (Q ω)) (hrev : ∀ ω, IsReversible π (Q ω))
    (hn : ∀ ω, ∃ i j, i ≠ j ∧ 0 < Q ω i j)
    (hQm : ∀ i j, Measurable fun ω => Q ω i j)
    (p : (ℕ → X → α × α) → ℕ → α → ℝ)
    (hp : ∀ᵐ g ∂Measure.infinitePi (fun _ : ℕ => pairLaw σ ν ρ (fun _ => π) Q),
      ∀ i, Tendsto (fun n => p (fun k => (g k).2) n i) atTop (𝓝 (π i))) :
    ∀ᵐ g ∂Measure.infinitePi (fun _ : ℕ => pairLaw σ ν ρ (fun _ => π) Q),
      ∀ᶠ n in atTop, IsUniqueMax (fun T => ∑ i ∈ range n, quartetSupport
        (fun q => quartetWeight (matchWeight (p (fun k => (g k).2) n)) q (g i).2) T)
        (unroot σ.clusters) := by
  have hm (i : α) : Measurable (fun _ : Ω => π i) := measurable_const
  have := pairLaw_probability (σ := σ) (π := fun _ => π)
    hρ (fun _ => hπ) (fun _ => hnorm) hQ hrev hm hQm
  let μ := pairLaw σ ν ρ (fun _ => π) Q
  refine array_unique_of_convergence (P := Measure.infinitePi (fun _ : ℕ => μ))
    hσ (w := fun n i g q => quartetWeight (matchWeight (p (fun k => (g k).2) n)) q (g i).2)
    (c := fun q => ∫ z, quartetWeight (matchWeight π) q z.2 ∂μ)
    (fun _ _ => pairFullGap_unbounded (π := fun _ => π) hσ hρ
      (fun _ => hπ) (fun _ => hnorm) hQ hrev hn hm hQm) ?_
  intro q
  have hi := pair_integrable (π := fun _ => π) σ hρ (fun _ => hπ) (fun _ => hnorm)
    hQ hrev hm hQm q
  have hscore := iid_average (μ := μ) (f := fun z => quartetWeight (matchWeight π) q z.2)
    ((measurable_of_finite (fun z => quartetWeight (matchWeight π) q z)).comp measurable_snd) hi
  filter_upwards [hp, hscore] with g hg hscore
  exact plugIn_average (y := fun i => (g i).2) (f := fun z => quartetWeight (matchWeight π) q z)
    (g := fun n z => quartetWeight (matchWeight (p (fun k => (g k).2) n)) q z)
    hscore (matchWeight_tendsto hπ hg q)

/-- Strong consistency of the fully observable score using the empirical
first-column frequencies at one taxon. Paper `thm:main`. -/
theorem pair_consistent_empirical (hσ : σ.IsBinary) (hρ : IsRateLaw ν ρ)
    (hπ : ∀ i, 0 < π i) (hnorm : ∑ i, π i = 1)
    (hQ : ∀ ω, IsRateMatrix (Q ω)) (hrev : ∀ ω, IsReversible π (Q ω))
    (hn : ∀ ω, ∃ i j, i ≠ j ∧ 0 < Q ω i j)
    (hQm : ∀ i j, Measurable fun ω => Q ω i j) (a : X) :
    ∀ᵐ g ∂Measure.infinitePi (fun _ : ℕ => pairLaw σ ν ρ (fun _ => π) Q),
      ∀ᶠ n in atTop, IsUniqueMax (fun T => ∑ i ∈ range n, quartetSupport
        (fun q => quartetWeight (matchWeight (firstFrequency a (fun k => (g k).2) n)) q (g i).2) T)
        (unroot σ.clusters) :=
  pair_consistent_estimate hσ hρ hπ hnorm hQ hrev hn hQm (firstFrequency a)
    (firstFrequency_tendsto σ hρ hπ hnorm hQ hrev hQm a)

end CasterGTR
