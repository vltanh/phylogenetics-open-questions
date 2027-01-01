module

public import CasterGTR.ExactClock

/-!
# Substitution distance under a population-specific rate field

Integrate the rate along each sampled lineage up to the gene MRCA. Above
species divergence both lineages follow the same population path, so their
accumulated substitution lengths have identical increments. The gene MRCA
height is the species divergence height plus a unit exponential wait.
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory Phylogenetics Caster Wastral

namespace CasterGTR.Calibration

variable {X α : Type*} [Fintype X] [DecidableEq X] [Fintype α] [DecidableEq α]
  {ρ : MSCRateField X} {π : α → ℝ} {Q : Matrix α α ℝ}

/-- Accumulated substitution length from sampling taxon `a` to height `t`. -/
def height (σ : SpeciesTree X) (ρ : MSCRateField X) (a : X) (t : ℝ) :=
  ∫ s in speciesHeight σ {a}..t, ρ (mscBranchAt σ {a} s) s

/-- Substitution distance given a wait of `t` coalescent units after species divergence. -/
def distance (σ : SpeciesTree X) (ρ : MSCRateField X) (a b : X) (t : ℝ) :=
  height σ ρ a (speciesHeight σ {a, b} + t) + height σ ρ b (speciesHeight σ {a, b} + t)

private theorem integrable_lineage (σ : SpeciesTree X)
    (hρ : IsRateLaw (Measure.dirac ()) (fun _ => ρ)) (a : X) (y z : ℝ) :
    IntervalIntegrable (fun s => ρ (mscBranchAt σ {a} s) s) volume y z :=
  intervalIntegrable_lineage σ (fun D => (hρ.measurable D).comp
    (measurable_prodMk_left (x := ()))) (hρ.intervalIntegrable ()) a y z

theorem continuous_height (σ : SpeciesTree X) (hρ : IsRateLaw (Measure.dirac ()) (fun _ => ρ))
    (a : X) : Continuous (height σ ρ a) :=
  intervalIntegral.continuous_primitive (integrable_lineage σ hρ a) _

theorem measurable_height (σ : SpeciesTree X) (hρ : IsRateLaw (Measure.dirac ()) (fun _ => ρ))
    (a : X) : Measurable (height σ ρ a) :=
  (continuous_height σ hρ a).measurable

theorem height_self (σ : SpeciesTree X) (ρ : MSCRateField X) (a : X) :
    height σ ρ a (speciesHeight σ {a}) = 0 := by
  simp [height]

theorem height_sub (σ : SpeciesTree X) (hρ : IsRateLaw (Measure.dirac ()) (fun _ => ρ))
    (a : X) (y z : ℝ) :
    height σ ρ a z - height σ ρ a y = ∫ s in y..z, ρ (mscBranchAt σ {a} s) s :=
  intervalIntegral.integral_interval_sub_left (integrable_lineage σ hρ a _ _)
    (integrable_lineage σ hρ a _ _)

theorem height_strictMono (σ : SpeciesTree X) (hρ : IsRateLaw (Measure.dirac ()) (fun _ => ρ))
    (a : X) : StrictMono (height σ ρ a) := by
  intro y z hyz
  rw [← sub_pos, height_sub σ hρ]
  exact intervalIntegral.intervalIntegral_pos_of_pos_on (integrable_lineage σ hρ a _ _)
    (fun _ _ => hρ.pos () _ _) hyz

/-- Above the divergence of `a` and `b`, the two paths use the same population. -/
theorem branch_eq (σ : SpeciesTree X) (a b : X) {s : ℝ} (hs : speciesHeight σ {a, b} ≤ s) :
    mscBranchAt σ {a} s = mscBranchAt σ {b} s := by
  have hL := σ.isHierarchy.lca_mem (insert_nonempty a {b})
  have h := subset_lca σ.clusters ({a, b} : Finset X)
  have ht : speciesHeight σ (lca σ.clusters {a, b}) ≤ s := (speciesHeight_lca σ _).trans_le hs
  exact (mscBranchAt_eq_of_subset σ (singleton_nonempty a)
    (singleton_subset_iff.mpr (by simp)) hL h ht).symm.trans
    (mscBranchAt_eq_of_subset σ (singleton_nonempty b)
      (singleton_subset_iff.mpr (by simp)) hL h ht)

/-- The difference between accumulated substitution lengths is constant above divergence. -/
theorem height_diff (σ : SpeciesTree X) (hρ : IsRateLaw (Measure.dirac ()) (fun _ => ρ))
    (a b : X) {y z : ℝ} (hy : speciesHeight σ {a, b} ≤ y) (hz : speciesHeight σ {a, b} ≤ z) :
    height σ ρ a z - height σ ρ a y = height σ ρ b z - height σ ρ b y := by
  rw [height_sub σ hρ, height_sub σ hρ]
  refine intervalIntegral.integral_congr fun s hs => ?_
  have hs' : speciesHeight σ {a, b} ≤ s := by
    rcases Set.mem_uIcc.mp hs with h | h
    · exact hy.trans h.1
    · exact hz.trans h.1
  simp only [branch_eq σ a b hs']

theorem continuous_distance (σ : SpeciesTree X) (hρ : IsRateLaw (Measure.dirac ()) (fun _ => ρ))
    (a b : X) : Continuous (distance σ ρ a b) :=
  ((continuous_height σ hρ a).add (continuous_height σ hρ b)).comp (continuous_id.const_add _)

theorem measurable_distance (σ : SpeciesTree X) (hρ : IsRateLaw (Measure.dirac ()) (fun _ => ρ))
    (a b : X) : Measurable (distance σ ρ a b) :=
  (continuous_distance σ hρ a b).measurable

theorem distance_nonneg (σ : SpeciesTree X) (hρ : IsRateLaw (Measure.dirac ()) (fun _ => ρ))
    (a b : X) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ distance σ ρ a b t := by
  have h (x : X) (hx : x ∈ ({a, b} : Finset X)) : 0 ≤ height σ ρ x (speciesHeight σ {a, b} + t) :=
    (height_self σ ρ x).symm.trans_le ((height_strictMono σ hρ x).monotone
      ((speciesHeight_mono σ (singleton_subset_iff.mpr hx)).trans (le_add_of_nonneg_right ht)))
  exact add_nonneg (h a (by simp)) (h b (by simp))

theorem distance_strictMono (σ : SpeciesTree X) (hρ : IsRateLaw (Measure.dirac ()) (fun _ => ρ))
    (a b : X) : StrictMono (distance σ ρ a b) :=
  ((height_strictMono σ hρ a).add (height_strictMono σ hρ b)).comp (strictMono_id.const_add _)

theorem distance_comm (σ : SpeciesTree X) (ρ : MSCRateField X) (a b : X) :
    distance σ ρ a b = distance σ ρ b a := by
  funext t
  rw [distance, distance, pair_comm a b, add_comm]

/-- On the common ancestral path, doubling either increment gives the change in distance. -/
theorem distance_sub (σ : SpeciesTree X) (hρ : IsRateLaw (Measure.dirac ()) (fun _ => ρ))
    (a b : X) {t : ℝ} (ht : 0 ≤ t) :
    distance σ ρ a b t - distance σ ρ a b 0 =
      2 * (height σ ρ a (speciesHeight σ {a, b} + t) - height σ ρ a (speciesHeight σ {a, b})) := by
  have h := height_diff σ hρ a b le_rfl (le_add_of_nonneg_right ht)
  simp only [distance, add_zero]
  linarith

private theorem height_sub_eq (σ : SpeciesTree X) (hρ : IsRateLaw (Measure.dirac ()) (fun _ => ρ))
    (a : X) (y z : ℝ) :
    height σ ρ a z - height σ ρ a y =
      lineageRateIntegral σ ρ a z - lineageRateIntegral σ ρ a y := by
  rw [height_sub σ hρ]
  unfold lineageRateIntegral
  rw [intervalIntegral.integral_interval_sub_left (integrable_lineage σ hρ a _ _)
    (integrable_lineage σ hρ a _ _)]

/-- The increments along gene-tree edges telescope, including changes in the species
population crossed by a single edge. -/
theorem path_length (σ : SpeciesTree X) (hρ : IsRateLaw (Measure.dirac ()) (fun _ => ρ))
    {T : TimedTree X} (hT : T.Built) (hl : T.tree.leafSet = univ)
    (hfit : ∀ C ∈ T.tree.clusters, speciesHeight σ C ≤ T.height C)
    {a b : X} (hab : a ≠ b) :
    cons_pathLength T.tree.clusters (mscSuLength σ ρ T) {a, b} =
      (height σ ρ a (T.mrcaHeight {a, b}) - height σ ρ a (T.height {a})) +
      (height σ ρ b (T.mrcaHeight {a, b}) - height σ ρ b (T.height {b})) := by
  rw [height_sub_eq σ hρ, height_sub_eq σ hρ]
  have hlen := hT.pairLength_eq hab (by simp [hl]) (by simp [hl]) (mscSuGeneTree σ ρ T)
    rfl (lineageRateIntegral σ ρ a) (lineageRateIntegral σ ρ b)
    (fun _ hC hCr h _ => mscSuLength_eq σ hT hfit ρ (integrable_lineage σ hρ a) hC hCr h)
    (fun _ hC hCr h _ => mscSuLength_eq σ hT hfit ρ (integrable_lineage σ hρ b) hC hCr h)
  rw [← hlen]
  unfold cons_pathLength
  rw [← hl]
  rfl

variable [MeasurableSpace α]

/-- A stationary substitution process on an MSC gene tree with deterministic rate field. -/
def law (σ : SpeciesTree X) (ρ : MSCRateField X) (π : α → ℝ) (Q : Matrix α α ℝ) :=
  Repeated.geneLaw σ (Measure.dirac ()) (fun _ => ρ) π Q

theorem law_probability (σ : SpeciesTree X) (hρ : IsRateLaw (Measure.dirac ()) (fun _ => ρ))
    (hπ : ∀ i, 0 < π i) (hnorm : ∑ i, π i = 1) (hQ : IsRateMatrix Q) (hrev : IsReversible π Q) :
    IsProbabilityMeasure (law σ ρ π Q) :=
  Repeated.geneLaw_probability hρ hπ hnorm hQ hrev

variable [MeasurableSingletonClass α]

/-- Pair marginals under the multispecies coalescent with population-specific rates. -/
theorem pair_law (σ : SpeciesTree X) (hρ : IsRateLaw (Measure.dirac ()) (fun _ => ρ))
    (hπ : ∀ i, 0 < π i) (hnorm : ∑ i, π i = 1)
    (hQ : IsRateMatrix Q) (hrev : IsReversible π Q) {a b : X} (hab : a ≠ b)
    (f : α → α → ℝ) :
    ∫ z, f (z.2 a) (z.2 b) ∂law σ ρ π Q =
      ∫ t, ∑ i, ∑ j, π i * transition Q (distance σ ρ a b t) i j * f i j ∂expMeasure 1 := by
  have hm := siteMass_measurable (π := fun _ => π) (Q := fun _ => Q) σ hρ
    (fun _ => measurable_const) (fun _ _ => measurable_const)
  have hp := siteMass_prob (π := fun _ => π) (Q := fun _ => Q) σ hρ
    (fun _ => hπ) (fun _ => hnorm) (fun _ => hQ) (fun _ => hrev)
  obtain ⟨B, hB⟩ := ExactClock.finite_bound (fun y : α × α => f y.1 y.2)
  refine (cons_integral_bind_pattern hm (hp.mono fun _ h => h.1) (hp.mono fun _ h => h.2)
    (ExactClock.measurable_pair a b f) (C := B) (fun z => hB (z.2 a, z.2 b))).trans ?_
  let d := fun p : ℝ × ℝ × ℝ =>
    (height σ ρ a p.1 - height σ ρ a p.2.1) + (height σ ρ b p.1 - height σ ρ b p.2.2)
  have hd : Measurable d := by
    have ha := measurable_height σ hρ a
    have hb := measurable_height σ hρ b
    exact ((ha.comp measurable_fst).sub (ha.comp (measurable_fst.comp measurable_snd))).add
      ((hb.comp measurable_fst).sub (hb.comp (measurable_snd.comp measurable_snd)))
  let F := fun p => ∑ i, ∑ j, π i * transition Q (d p) i j * f i j
  have hF : Measurable F := Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    (measurable_const.mul (measurable_transition_apply (Q := fun _ => Q)
      hd (fun _ _ => measurable_const) i j)).mul measurable_const
  have hm' : Measurable fun p => ∑ x, siteMass σ (fun _ : Unit => ρ)
      (fun _ => π) (fun _ => Q) p x * f (x a) (x b) :=
    Finset.measurable_sum _ fun x _ => (hm x).mul measurable_const
  rw [Measure.prod_dirac, integral_map measurable_prodMk_right.aemeasurable
    hm'.aestronglyMeasurable]
  have hh := ExactClock.pair_heights σ hab
  calc
    _ = ∫ ω, F ((mscGeneTree σ ω).mrcaHeight {a, b}, (mscGeneTree σ ω).height {a},
          (mscGeneTree σ ω).height {b}) ∂mscSourcesLaw X := by
      refine integral_congr_ae ?_
      filter_upwards [ae_mscGeneTree_spec σ, cons_ae_mscGeneTree σ] with ω hω hc
      simp only [siteMass]
      rw [ExactClock.pair_marginal hc.1.1 _ hQ hrev hab,
        path_length σ hρ hω.1 hω.2.1 hω.2.2 hab]
    _ = _ := by
      rw [← integral_map hh.measurable.aemeasurable hF.aestronglyMeasurable,
        hh.map_eq, integral_map (by fun_prop) hF.aestronglyMeasurable]
      simp only [F, d, height_self, sub_zero, distance]

end CasterGTR.Calibration
