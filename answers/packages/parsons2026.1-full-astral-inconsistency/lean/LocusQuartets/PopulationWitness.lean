module

public import LocusQuartets.Joint
public import LocusQuartets.PopulationProduct

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Coupling

open MeasureTheory Filter Topology Six
open Root (Split)
open scoped Classical

/-- A vector of integer counts bounded by the number of copy choices. -/
def Counts (k : ℕ) (x : Vector) : Prop :=
  ∀ i, ∃ j : ℕ, j ≤ (k+1)^4 ∧ x i = (j:ℝ)

theorem zero_counts (k : ℕ) : Counts k 0 := fun _ => ⟨0,Nat.zero_le _,by simp⟩

theorem centered_counts (s : Split) : Counts 0 (centered s) := by
  intro i
  by_cases h : s = i
  · exact ⟨1,by decide,by simp [centered,h]⟩
  · exact ⟨0,by decide,by simp [centered,h]⟩

private theorem ancestral_support (p : Root.Pattern) (m k : ℕ) (agg : Bool)
    (s : Split) (F : Vector → ℝ) (hf : ∀ x, Counts k x → F x = 0)
    (h : ∀ t : Root.Tree, t.On m → ∀ i, Root.score p agg i t 0 1 ≤ (k+1)^4) :
    ancestral p m agg s F = 0 := by
  unfold ancestral
  suffices he : ((Root.histories (Root.size m - 1) m).map (fun a =>
      (a.1:ℝ) * F (fun i => Root.score p agg (orient s i) a.2 0 1))).sum = 0 by rw [he,zero_div]
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  have ht := Root.shape_on (List.mem_map_of_mem (f := Prod.snd) ha)
  rw [hf _ (fun i => ⟨_,h a.2 ht (orient s i),rfl⟩),mul_zero]

variable (p : Rates) (agg : Bool) (t : ℝ) (ht : 0 < t)

theorem solo_support (F : Vector → ℝ)
    (hf : ∀ x, Counts 1 x → F x = 0) (a : Bool) : solo agg a F = 0 :=
  ancestral_support _ _ 1 _ _ _ hf (fun _ h i => (Root.central_bound h _ i).trans (by decide))

private theorem twin_support (F : Vector → ℝ)
    (hf : ∀ x, Counts 2 x → F x = 0) (a b : Bool) (i : Split) : twin agg a b i F = 0 :=
  ancestral_support _ _ 2 _ _ _ hf (fun _ h j => (Root.doubles_bound h _ j).trans (by decide))

theorem pairs_support (F : Vector → ℝ)
    (hf : ∀ x, Counts 2 x → F x = 0) : sixPairs agg F = 0 := by
  simp only [sixPairs,twin_support agg F hf,mul_zero,add_zero]

private theorem guard_zero (x y : ℝ) {a b : ℝ} (ha : a = 0) (hb : b = 0) :
    guardClock x y a b = 0 := by simp [guardClock,ha,hb]

private theorem scale_zero (x : ℝ) {a : ℝ} (ha : a = 0) : x * a = 0 := by simp [ha]

private theorem sum_zero {a b : ℝ} (ha : a = 0) (hb : b = 0) : a + b = 0 := by simp [ha,hb]

/-- Tests supported outside the copy bound have zero integral in
each proposal stratum of the witnessing law. -/
theorem vectors_support (c : Option Bool) (k : ℕ) (F : Vector → ℝ)
    (hf : ∀ x, Counts k x → F x = 0) : vectors p agg t c k F = 0 := by
  have hz := hf _ (zero_counts k)
  match k with
  | 0 =>
    have hc (s : Split) := hf _ (centered_counts s)
    cases c <;> simp [vectors,guardClock,star,hc,hz]
  | 1 =>
    have hs (r : ℝ) (a : Bool) := guard_zero p.clock (p.height t)
      (sum_zero (scale_zero (r*p.hit) (solo_support agg F hf a))
        (scale_zero (1-r*p.hit) hz)) hz
    cases c with
    | none =>
      exact sum_zero
        (sum_zero (scale_zero (p.single t (p.early t)) (hs 2 true))
          (scale_zero (p.single t (p.middle t)) (guard_zero p.clock (p.upper t) hz hz)))
        (scale_zero (p.single t (p.fringe t)) hz)
    | some b =>
      exact sum_zero
        (sum_zero (scale_zero (p.single t (p.early t)) hz)
          (scale_zero (p.single t (p.middle t)) (hs (pairsIn b) false)))
        (scale_zero (p.single t (p.fringe t)) hz)
  | 2 =>
    cases c with
    | none =>
      exact sum_zero (scale_zero (p.both t) (guard_zero p.clock (p.height t)
        (sum_zero (scale_zero p.bothOrders (pairs_support agg F hf))
          (scale_zero (1-6*p.bothOrders) hz)) hz)) (scale_zero (p.elsewhere t) hz)
    | some _ => exact scale_zero (proposals (p.load t) 2) hz
  | k+3 => simp [vectors,hz]

section Law

variable {d : ℕ → Species.Draw Record} [MeasurableSpace (Space d)]
    [DiscreteMeasurableSpace (Space d)] {z : ℝ}

theorem marginal_counts (hz : 0 ≤ z) (c : Option Bool)
    (hs : ∀ k (F : Vector → ℝ), (∀ x, Counts k x → F x = 0) →
      proposals z k * (d k).mean (fun r => F (r c)) = 0) :
    ∀ᵐ u ∂sample d z, Counts u.1 (readout d u c) := by
  let μ := sample d z
  have : IsProbabilityMeasure μ := probability d _ hz
  let bad (k : ℕ) (x : Vector) := if Counts k x then (0:ℝ) else 1
  let S (k : ℕ) := {u : Space d | u.1 = k ∧ bad k (readout d u c) ∈ ({1} : Set ℝ)}
  have hn (k : ℕ) : μ (S k) = 0 := by
    apply (measureReal_eq_zero_iff (measure_ne_top μ _)).mp
    have he := marginal d _ hz k (fun r => bad k (r c)) {1}
    let F (x : Vector) := ({1} : Set ℝ).indicator (1 : ℝ → ℝ) (bad k x)
    exact he.trans (hs k F (by intro x hx; simp [F,bad,hx]))
  apply ae_iff.mpr
  apply measure_mono_null _ (measure_iUnion_null hn)
  intro u hu
  change ¬ Counts u.1 (readout d u c) at hu
  exact Set.mem_iUnion.mpr ⟨u.1,rfl,ite_eq_right hu⟩

theorem sample_bound (hz : 0 ≤ z)
    (hs : ∀ c k (F : Vector → ℝ), (∀ x, Counts k x → F x = 0) →
      proposals z k * (d k).mean (fun r => F (r c)) = 0) :
    ProposalCounts (sample d z) Sigma.fst z ∧
    ∀ f : Frame Taxon, ∀ᵐ u ∂sample d z,
      |f.weight (toWeights (readout d u))| ≤ ((u.1:ℝ)+1)^4 := by
  refine ⟨⟨fun _ _ => MeasurableSet.of_discrete,fun k => ?_⟩,fun f => ?_⟩
  · simpa [Species.Draw.mean_const] using (marginal d _ hz k (fun _ => 0) Set.univ)
  · let i := key {f.x,f.y} {f.z,f.w}
    filter_upwards [marginal_counts hz i.1 (hs _)] with u hu
    obtain ⟨a,ha,he⟩ := hu i.2
    change |readout d u i.1 i.2| ≤ _
    rw [he,abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast ha

end Law

theorem sample_copy_bound [MeasurableSpace (Space (joint p agg t ht))]
    [DiscreteMeasurableSpace (Space (joint p agg t ht))] :
    CopyBound (sample (joint p agg t ht) (p.load t))
      (fun u => toWeights (readout (joint p agg t ht) u)) (p.load t) :=
  ⟨Sigma.fst,sample_bound (d := joint p agg t ht) (p.load_pos ht).le
    (fun c k F hf => (conditional p agg t ht c k F).trans (vectors_support p agg t c k F hf))⟩

include ht in
/-- A common family vector realizes the projected rows, with symmetric
split weights and a common proposal count satisfying the copy bound. -/
theorem bounded_realization {B : Six.Tree} (hb : TrueTree B) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (W : ℕ → Ω → Weights Taxon), p.Observations agg pairs B t μ W ∧
        (∀ i ω A C, W i ω A C = W i ω C A) ∧ (∀ i, CopyBound μ (W i) (p.load t)) := by
  let d := joint p agg t ht
  let _ : MeasurableSpace (Space d) := ⊤
  let _ : DiscreteMeasurableSpace (Space d) := ⟨fun _ => trivial⟩
  let μ := sample d (p.load t)
  let _ : IsProbabilityMeasure μ := probability d _ (p.load_pos ht).le
  let Y (u : Space d) := toWeights (readout d u)
  refine ⟨ℕ → Space d,inferInstance,Measure.infinitePi (fun _ : ℕ => μ),
    inferInstance,fun i ω => Y (ω i),?_,fun _ _ => symmetric _,
    (sample_copy_bound p agg t ht).product⟩
  refine p.observations_product _ _ _ _ μ Y Sigma.fst (fun _ _ => MeasurableSet.of_discrete)
    (fun _ _ _ _ => MeasurableSet.of_discrete) ?_
  intro f hf
  refine ⟨silent,fun k A _ => ?_⟩
  exact (marginal d _ (p.load_pos ht).le k (value f) A).trans
    (joint_test p agg t ht hb hf k (A.indicator 1))

/-- The expected wrong optimum is attained in the projected experiment
with integrable objective scores for every tree. -/
theorem wrong_population (h : p.u = 0) :
    ∃ B T : Six.Tree, TrueTree B ∧ FalseTree T ∧ T ≠ B ∧
      ∀ᶠ t in 𝓝[>] 0, ∃ (Ω : Type) (_ : MeasurableSpace Ω)
        (μ : Measure Ω) (_ : IsProbabilityMeasure μ) (W : ℕ → Ω → Weights Taxon),
        p.Observations agg pairs B t μ W ∧ (∀ i ω A C, W i ω A C = W i ω C A) ∧
        (∀ i, CopyBound μ (W i) (p.load t)) ∧
        (∀ U, Integrable (fun ω => objective (W 0 ω) U) μ) ∧
        (∀ U, Optimal (population μ (W 0)) U ↔ U = T) ∧ Selects μ W (fun U => U = T) := by
  obtain ⟨B,T,hb,hu,hne,hp⟩ := population_counterexample p h
  refine ⟨B,T,hb,hu,hne,?_⟩
  filter_upwards [hp agg,time_pos] with t hc ht
  obtain ⟨Ω,M,μ,I,W,ho,hs,hw⟩ := bounded_realization p agg t ht hb
  exact ⟨Ω,M,μ,I,W,ho,hs,hw,hc Ω μ W ho (hw 0)⟩

end LocusQuartets.Coupling
