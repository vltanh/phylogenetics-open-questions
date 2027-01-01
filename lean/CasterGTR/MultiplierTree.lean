module

public import CasterGTR.MixedLaw
public import CasterGTR.Multiplier

/-!
# A balanced species tree with rate variation shared across populations

The root is at height zero. The cherries have height −δ and the leaves
have height −δ−1. The scalar drawn at each locus multiplies all branches.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Phylogenetics Wastral Caster Finset

namespace CasterGTR.Multiplier

variable {δ k L H u g₀ g₁ : ℝ}

def clusters : Finset (Finset (Fin 4)) := {univ, {0,1}, {2,3}, {0}, {1}, {2}, {3}}

def tree (hδ : 0 < δ) : SpeciesTree (Fin 4) where
  clusters := clusters
  univ_mem := by decide
  singleton_mem := by decide
  nonempty_of_mem := by decide
  laminar := by decide
  length := fun D => if D.card = 1 then 1 else δ
  length_pos _ _ _ := by split <;> positivity

theorem binary (hδ : 0 < δ) : (tree hδ).IsBinary := by
  simp only [SpeciesTree.IsBinary, tree]
  decide +kernel

def term (L H : ℝ) (i : Fin 4) := if i = 0 ∨ i = 2 then L else H

def extra (δ : ℝ) (i j : Fin 4) := if i.val / 2 = j.val / 2 then 0 else δ

private def cherry (i : Fin 4) : Finset (Fin 4) := if i.val / 2 = 0 then {0,1} else {2,3}

theorem tip_height (hδ : 0 < δ) (i : Fin 4) :
    speciesHeight (tree hδ) {i} = -δ-1 := by
  have hc : ∀ x, (clusters.filter fun B => {x} ⊆ B ∧ B ≠ univ) = {cherry x, {x}} := by
    decide
  have hn : ∀ x, cherry x ≠ {x} := by decide
  have hl : ∀ x, (cherry x).card = 2 := by decide
  unfold speciesHeight
  rw [show (tree hδ).clusters = clusters from rfl, hc, sum_insert (by simpa using hn i), sum_singleton]
  simp [tree, hl]
  ring

theorem pair_height (hδ : 0 < δ) {i j : Fin 4} (hij : i ≠ j) :
    speciesHeight (tree hδ) {i,j} = -δ + extra δ i j := by
  have hc : ∀ x y, x ≠ y → (clusters.filter fun B => {x,y} ⊆ B ∧ B ≠ univ) =
      if x.val / 2 = y.val / 2 then {cherry x} else ∅ := by decide
  have hl : ∀ x, (cherry x).card = 2 := by decide
  unfold speciesHeight extra
  rw [show (tree hδ).clusters = clusters from rfl, hc i j hij]
  split <;> simp [tree, hl]

def mix : Measure Bool := uniformOn Set.univ

def scalar (g₀ g₁ : ℝ) (ω : Bool) := if ω then g₁ else g₀

def field (L H u g₀ g₁ : ℝ) : Bool → MSCRateField (Fin 4) :=
  fun ω D _ => scalar g₀ g₁ ω *
    (if D = {0} ∨ D = {2} then L else if D = {1} ∨ D = {3} then H else u)

theorem rate_law (hLH : 0 < L ∧ L < H) (hu : 0 < u) (hg₀ : 0 < g₀) (hg : g₀ < g₁) :
    Caster.IsRateLaw mix (field L H u g₀ g₁) where
  probability := isProbabilityMeasure_uniformOn' Set.finite_univ Set.univ_nonempty MeasurableSet.univ
  measurable D :=
    (measurable_of_finite (fun ω => field L H u g₀ g₁ ω D 0)).comp measurable_fst
  pos ω D _ := by
    have := hg₀.trans hg
    have hL := hLH.1
    have hH := hL.trans hLH.2
    unfold field scalar
    split_ifs <;> positivity
  intervalIntegrable _ _ a b := continuous_const.intervalIntegrable a b

private theorem terminal_branch (hδ : 0 < δ) (i : Fin 4) {s : ℝ} (hs : -δ-1 ≤ s) (ht : s < -δ) :
    mscBranchAt (tree hδ) {i} s = {i} := by
  have h₁ : speciesHeight (tree hδ) {i} ≤ s := by rwa [tip_height]
  ext j
  rw [mem_singleton]
  constructor
  · intro hj
    by_contra hji
    have h₂ : s < speciesHeight (tree hδ) {i,j} := by
      rw [pair_height hδ (Ne.symm hji)]
      unfold extra
      split <;> linarith
    exact (Calibration.Mixed.in_before (tree hδ) h₁ h₂).2 hj
  · rintro rfl
    exact singleton_subset_iff.mp (mscBranchAt_spec (tree hδ) (singleton_nonempty j)
      ((tree hδ).singleton_mem j) Subset.rfl h₁).2.1

private theorem ancestral_branch (hδ : 0 < δ) (i : Fin 4) {s : ℝ} (hs : -δ ≤ s) :
    1 < (mscBranchAt (tree hδ) {i} s).card := by
  have hc : ∀ x : Fin 4, ∃ y : Fin 4, x ≠ y ∧ x.val / 2 = y.val / 2 := by decide
  obtain ⟨j,hij,h⟩ := hc i
  have h₁ : speciesHeight (tree hδ) {i,j} ≤ s := by
    simpa [pair_height hδ hij, extra, h] using hs
  have ha := Calibration.Mixed.in_above (tree hδ) h₁
  exact one_lt_card.mpr ⟨i, ha.1, j, ha.2, hij⟩

/-- Integrated rate from sampling a tip to any height at or above
the cherry. -/
theorem lineage (hδ : 0 < δ) (hρ : Caster.IsRateLaw mix (field L H u g₀ g₁))
    (ω : Bool) (i : Fin 4)
    {t : ℝ} (ht : -δ ≤ t) :
    Calibration.height (tree hδ) (field L H u g₀ g₁ ω) i t =
      scalar g₀ g₁ ω * (term L H i + u*(t+δ)) := by
  let F := fun s => field L H u g₀ g₁ ω (mscBranchAt (tree hδ) {i} s) s
  have hf (a b) : IntervalIntegrable F volume a b :=
    intervalIntegrable_lineage (tree hδ) (r := field L H u g₀ g₁ ω) (fun _ => measurable_const)
      (hρ.intervalIntegrable ω) i a b
  have h₁ : (∫ s in -δ-1..-δ, F s) = ∫ _ in -δ-1..-δ, scalar g₀ g₁ ω * term L H i := by
    refine intervalIntegral.integral_congr_uIoo fun s hs => ?_
    rw [Set.uIoo_of_le (by linarith)] at hs
    dsimp only [F]
    rw [terminal_branch hδ i hs.1.le hs.2]
    fin_cases i <;> norm_num [field, term]
  have h₂ : (∫ s in -δ..t, F s) = ∫ _ in -δ..t, scalar g₀ g₁ ω * u := by
    refine intervalIntegral.integral_congr_uIoo fun s hs => ?_
    rw [Set.uIoo_of_le ht] at hs
    have hn (j : Fin 4) : mscBranchAt (tree hδ) {i} s ≠ {j} := by
      intro he
      have ha := ancestral_branch hδ i hs.1.le
      simp [he] at ha
    simp [F, field, hn]
  unfold Calibration.height
  rw [tip_height]
  change (∫ s in -δ-1..t, F s) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf _ (-δ)) (hf _ _),
    h₁, h₂, intervalIntegral.integral_const, intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

theorem pair_distance (hδ : 0 < δ) (hρ : Caster.IsRateLaw mix (field L H u g₀ g₁))
    (ω : Bool)
    {i j : Fin 4} (hij : i ≠ j) {w : ℝ} (hw : 0 ≤ w) :
    Calibration.distance (tree hδ) (field L H u g₀ g₁ ω) i j w =
      scalar g₀ g₁ ω * (term L H i + term L H j + 2*u*(extra δ i j+w)) := by
  have he : 0 ≤ extra δ i j := by unfold extra; split <;> positivity
  have ht : -δ ≤ -δ + extra δ i j + w := by linarith
  rw [Calibration.distance, pair_height hδ hij, lineage hδ hρ ω i ht,
    lineage hδ hρ ω j ht]
  ring

/-- Each mode of the observed pair matrix integrates over the waiting
time past divergence and the common scalar drawn for the locus. -/
theorem pair_factor (hδ : 0 < δ) (hk : 0 ≤ k)
    (hLH : 0 < L ∧ L < H) (hu : 0 < u) (hg₀ : 0 < g₀) (hg : g₀ < g₁)
    {i j : Fin 4} (hij : i ≠ j) :
    (∫ ω, Calibration.decay (tree hδ) (field L H u g₀ g₁ ω) k i j ∂mix) =
      pooled k u g₀ g₁ (term L H i) (term L H j) (extra δ i j) := by
  have he (ω : Bool) : Calibration.decay (tree hδ) (field L H u g₀ g₁ ω) k i j =
      ∫ w, Real.exp (-k * scalar g₀ g₁ ω * (term L H i + term L H j +
        2*u*(extra δ i j + w))) ∂expMeasure 1 := by
    apply integral_congr_ae
    filter_upwards [ae_nonneg_expMeasure 1] with w hw
    rw [pair_distance hδ (rate_law hLH hu hg₀ hg) ω hij hw,
      mul_assoc (-k) (scalar g₀ g₁ ω)]
  rw [mix, integral_uniformOn_univ, Fintype.sum_bool, Fintype.card_bool, he, he,
    ← pooled_integral hk hu hg₀ (hg₀.trans hg)]
  simp only [scalar, Bool.false_eq_true, ↓reduceIte, Nat.cast_ofNat]
  ring

end CasterGTR.Multiplier
