module

public import CasterGTR.CoupledLaw
public import CasterGTR.Population
import Mathlib.Tactic.FinCases

/-! # The species caterpillar in the full population model -/

@[expose] public noncomputable section

open Finset MeasureTheory Phylogenetics Caster Wastral
open Wastral.QuartetSpeciesTree (caterpillar)

namespace CasterGTR.History.Coupling

variable {h τ T r : ℝ} {v : Leaves → ℝ}

def clades : Finset (Finset Leaves) := {{0},{1},{2},{3},{0,1},{0,1,2},univ}

def duration (h τ T : ℝ) (D : Finset Leaves) : ℝ :=
  if D = {0} ∨ D = {1} then τ-h else if D = {2} then τ else if D = {3} then τ+T
  else if D = {0,1} then h else T

def species (hh : 0 < h) (ht : h < τ) (hT : 0 < T) : SpeciesTree Leaves where
  clusters := clades
  univ_mem := by decide
  singleton_mem := by decide
  nonempty_of_mem := by decide
  laminar := by decide
  length := duration h τ T
  length_pos _ _ _ := by unfold duration; split_ifs <;> linarith

theorem binary (hh : 0 < h) (ht : h < τ) (hT : 0 < T) :
    (species hh ht hT).IsBinary := by
  simp only [SpeciesTree.IsBinary, species]
  decide +kernel

def center (h T : ℝ) := -h-T

variable (hh : 0 < h) (ht : h < τ) (hT : 0 < T)

theorem crown_height : speciesHeight (species hh ht hT) {0,1} = center h T := by
  have hc : (clades.filter fun B => {0,1} ⊆ B ∧ B ≠ univ) = {{0,1},{0,1,2}} := by decide
  unfold speciesHeight
  rw [show (species hh ht hT).clusters = clades from rfl,hc,
    sum_pair (by decide)]
  simp only [species, duration, center]
  simp +decide; ring

theorem stem_height : speciesHeight (species hh ht hT) {0,1,2} = -T := by
  have hc : (clades.filter fun B => {0,1,2} ⊆ B ∧ B ≠ univ) = {{0,1,2}} := by decide
  unfold speciesHeight
  rw [show (species hh ht hT).clusters = clades from rfl,hc, sum_singleton]
  simp +decide [species,duration]

private def upper (i : Leaves) : Finset (Finset Leaves) :=
  if i = 3 then ∅ else if i = 2 then {{0,1,2}} else {{0,1},{0,1,2}}

theorem sampling_height (i : Leaves) :
    speciesHeight (species hh ht hT) {i} = -τ-T := by
  have hc : ∀ x, (clades.filter fun B => {x} ⊆ B ∧ B ≠ univ) = insert {x} (upper x) := by decide
  have hn : ∀ x, {x} ∉ upper x := by decide
  unfold speciesHeight
  rw [show (species hh ht hT).clusters = clades from rfl,hc, sum_insert (hn i)]
  fin_cases i <;> simp +decide [upper, species, duration, sum_insert] <;> ring

theorem induced :
    (caterpillar h T (τ-h) (τ-h) τ (τ+T)).IsInducedBy
      (species hh ht hT) (Function.Embedding.refl Leaves) := by
  constructor
  · intro D
    simp only [Finset.map_refl, inter_univ, exists_eq_right]
    exact ⟨fun hD => ⟨(species hh ht hT).nonempty_of_mem D hD,hD⟩, And.right⟩
  · intro D hD
    simp only [Finset.map_refl,crown_height]
    change D ∈ clades at hD
    simp only [clades,mem_insert,mem_singleton] at hD
    rcases hD with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [sampling_height,crown_height,stem_height, QuartetSpeciesTree.nodeHeight,center] <;>
      simp +decide [speciesHeight] <;> ring

def endTip (h T : ℝ) (i : Leaves) := center h T + entry h T i

theorem pair_height (i j : Leaves) (hn : i ≠ j) :
    speciesHeight (species hh ht hT) {i,j} =
      if i = 3 ∨ j = 3 then 0 else if i = 2 ∨ j = 2 then -T else center h T := by
  have hp : ∀ x y : Leaves, x ≠ y →
      (clades.filter fun B => {x,y} ⊆ B ∧ B ≠ univ) =
      if x = 3 ∨ y = 3 then ∅ else if x = 2 ∨ y = 2 then {{0,1,2}} else {{0,1},{0,1,2}} := by
    decide
  unfold speciesHeight
  rw [show (species hh ht hT).clusters = clades from rfl,hp i j hn]
  split_ifs <;> simp +decide [species, duration, center, sum_insert]
  ring

theorem pair_tip (i j : Leaves) (hn : i ≠ j) :
    endTip h T i ≤ speciesHeight (species hh ht hT) {i,j} := by
  rw [pair_height hh ht hT i j hn]
  fin_cases i <;> simp [endTip,entry,center] <;> split_ifs <;> linarith

private def peer (i : Leaves) : Leaves := if i = 0 then 1 else 0

private theorem before_entry (i : Leaves) {s : ℝ} (hs : -τ-T ≤ s) (he : s < endTip h T i) :
    mscBranchAt (species hh ht hT) {i} s = {i} := by
  have h₁ : speciesHeight (species hh ht hT) {i} ≤ s := by rwa [sampling_height]
  ext j
  rw [mem_singleton]
  constructor
  · intro hj
    by_contra hji
    exact (Calibration.Mixed.in_before _ h₁
      (he.trans_le (pair_tip hh ht hT i j (Ne.symm hji)))).2 hj
  · rintro rfl
    exact singleton_subset_iff.mp (mscBranchAt_spec (species hh ht hT) (singleton_nonempty j)
      ((species hh ht hT).singleton_mem j) Subset.rfl h₁).2.1

private theorem after_entry (i : Leaves) {s : ℝ} (hs : endTip h T i ≤ s) :
    1 < (mscBranchAt (species hh ht hT) {i} s).card := by
  have hi : i ≠ peer i := (show ∀ j, j ≠ peer j by decide) i
  have he : speciesHeight (species hh ht hT) {i,peer i} = endTip h T i := by
    rw [pair_height hh ht hT i _ hi]
    fin_cases i <;> norm_num [endTip,center,entry,peer]
    ring
  have hp := Calibration.Mixed.in_above _ (he.le.trans hs)
  exact one_lt_card.mpr ⟨i,hp.1,peer i,hp.2,hi⟩

def rates (v : Leaves → ℝ) (r : ℝ) : MSCRateField Leaves :=
  fun D _ => if D = {0} then v 0 else if D = {1} then v 1 else
    if D = {2} then v 2 else if D = {3} then v 3 else r

theorem rate_law (hv : ∀ i, 0 < v i) (hr : 0 < r) :
    IsRateLaw (Measure.dirac ()) (fun _ => rates v r) where
  probability := inferInstance
  measurable _ := measurable_const
  pos _ _ _ := by unfold rates; split_ifs <;> first | exact hr | apply hv
  intervalIntegrable _ _ a b := continuous_const.intervalIntegrable a b

theorem lineage (v : Leaves → ℝ) (r : ℝ) (i : Leaves) {t : ℝ} (ht' : endTip h T i ≤ t) :
    Calibration.height (species hh ht hT) (rates v r) i t =
      v i * (τ-h+entry h T i) + r*(t-endTip h T i) := by
  let F := fun s => rates v r (mscBranchAt (species hh ht hT) {i} s) s
  have hf (a b) : IntervalIntegrable F volume a b :=
    intervalIntegrable_lineage (species hh ht hT) (r := rates v r) (fun _ => measurable_const)
      (fun _ _ _ => continuous_const.intervalIntegrable _ _) i a b
  have h₀ : -τ-T ≤ endTip h T i := by
    fin_cases i <;> norm_num [endTip,center,entry] <;> linarith
  have h₁ : (∫ s in -τ-T..endTip h T i, F s) = ∫ _ in -τ-T..endTip h T i, v i := by
    refine intervalIntegral.integral_congr_uIoo fun s hs => ?_
    rw [Set.uIoo_of_le h₀] at hs
    dsimp only [F]
    rw [before_entry hh ht hT i hs.1.le hs.2]
    fin_cases i <;> norm_num [rates]
  have h₂ : (∫ s in endTip h T i..t, F s) = ∫ _ in endTip h T i..t, r := by
    refine intervalIntegral.integral_congr_uIoo fun s hs => ?_
    rw [Set.uIoo_of_le ht'] at hs
    have hn (j : Leaves) : mscBranchAt (species hh ht hT) {i} s ≠ {j} := by
      intro he
      have ha := after_entry hh ht hT i hs.1.le
      simp [he] at ha
    simp [F,rates,hn]
  unfold Calibration.height
  rw [sampling_height]
  change (∫ s in -τ-T..t, F s) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf _ (endTip h T i)) (hf _ _),
    h₁, h₂, intervalIntegral.integral_const, intervalIntegral.integral_const]
  simp only [smul_eq_mul,endTip,center]
  ring

end CasterGTR.History.Coupling
