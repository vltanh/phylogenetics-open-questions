module

public import LocusQuartets.Procedure
public import LocusQuartets.Conjecture

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Focal

open Root Kingman MeasureTheory Filter Topology

private theorem below_nonempty {m : ℕ} {desc : ℕ → ℕ}
    (h : ∀ i ∈ lineages m, i ∈ lineages (desc (2^i))) : Nonempty (Below m desc) := by
  have hx (j : ℕ) (hj : 0 < desc j) : ∃ t : Root.Tree, t.On (desc j) := by
    have hn : histories (size (desc j) - 1) (desc j) ≠ [] := by
      intro he
      have := count_pos hj
      simp [count,he] at this
    obtain ⟨q,hq⟩ := List.exists_mem_of_ne_nil _ hn
    exact ⟨q.2,shape_on (List.mem_map_of_mem (f := Prod.snd) hq)⟩
  let : Inhabited Root.Tree := ⟨.leaf 1⟩
  choose! g hg using hx
  exact ⟨⟨g,fun i hi => hg _ ((lineages_nonempty _).mp ⟨i,h i hi⟩)⟩⟩

instance : Nonempty Daughters := by
  have hd (x y : Bool) : Nonempty (Below (mask x y) (doublesDesc x y)) := by
    refine below_nonempty fun i hi => (mem_doublesDesc x y).mpr (.inl ⟨by simp [lineages],?_⟩)
    have he : lineages (mask x y) ⊆ lineages 255 := by cases x <;> cases y <;> decide +kernel
    exact he hi
  have hc (x : Bool) : Nonempty (Below (centralMask x) (centralDesc x)) := by
    refine below_nonempty fun i hi => (mem_centralDesc x).mpr (.inl ⟨by simp [lineages],?_⟩)
    have he : lineages (centralMask x) ⊆ lineages 63 := by cases x <;> decide +kernel
    exact he hi
  exact ⟨⟨fun x y => Draw.point (Classical.choice (hd x y)),
    fun x => Draw.point (Classical.choice (hc x))⟩⟩

instance : Nonempty Survey :=
  let u : PairExposure := ⟨⟨2,le_rfl⟩,2,le_rfl,le_rfl⟩
  let v : Plain := ⟨15,7,false,rfl,rfl⟩
  let z : ∀ k, Draw (Report k) := fun _ => Draw.point ⟨0,0,0⟩
  ⟨⟨u,u,Draw.point v,Classical.arbitrary _,z 0,z 1,Draw.point none,z 1,
    Draw.point none,z 1,z 2,Draw.point none,z 2,z⟩⟩

variable {p : Rates} {agg : Bool} {t : ℝ} {B T : Six.Tree}

/-- Every admissible choice of the conditional forests and unexposed
reports gives a probability measure on the focal score difference. -/
theorem Survey.distribution (a : Survey) (e : Layout p) (agg : Bool)
    (v : View) (ht : 0 < t) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ∀ A : Set ℝ, MeasurableSet A →
      ν.real A = ∑' k, a.run e agg t v (A.indicator 1) k := by
  obtain ⟨d,hd⟩ := a.project e agg t ht
  exact ⟨_,p.probability agg v d ht,fun A hA =>
    (p.law_events agg v d ht hA).trans (tsum_congr fun k => (hd v _ k).symm)⟩

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → Weights Six.Taxon} {K : Ω → ℕ}

/-- A single family has one proposal count and one vector of weights.
The underlying forests may be exposed differently for each ordering
of the focal species. No factorization over frames is required. -/
structure Sample (p : Rates) (agg : Bool) (B : Six.Tree) (t : ℝ)
    (μ : Measure Ω) (Y : Ω → Weights Six.Taxon) (K : Ω → ℕ) : Prop where
  count : Measurable K
  votes : ∀ A C, Measurable fun ω => Y ω A C
  rows : ∀ f : Frame Six.Taxon, Six.pairs.Faces f → ∃ (a : Survey) (e : Layout p),
    ∀ k (A : Set ℝ), MeasurableSet A →
      μ.real {ω | K ω = k ∧ f.weight (Y ω) - (Frame.cross f).weight (Y ω) ∈ A} =
        a.run e agg t (Six.pairs.view B f) (A.indicator 1) k

theorem Sample.product (ht : 0 < t) (h : Sample p agg B t μ Y K) :
    p.Observations agg Six.pairs B t (Measure.infinitePi (fun _ : ℕ => μ))
      (fun i ω => Y (ω i)) := by
  refine p.observations_product agg _ B t μ Y K h.count h.votes ?_
  intro f hf
  obtain ⟨a,e,ha⟩ := h.rows f hf
  obtain ⟨d,hd⟩ := a.project e agg t ht
  exact ⟨d,fun k A hA => (ha k A hA).trans (hd _ _ _)⟩

theorem selects (h : Six.Predicts p agg B T) :
    ∀ᶠ t in 𝓝[>] 0, ∀ (Y : Ω → Weights Six.Taxon) (K : Ω → ℕ),
      Sample p agg B t μ Y K →
        Selects (Measure.infinitePi (fun _ : ℕ => μ))
          (fun i ω => Y (ω i)) (fun U => U = T) := by
  filter_upwards [h,time_pos] with t ht hpos
  exact fun Y K hY => ht _ _ _ (hY.product hpos)

end LocusQuartets.Focal
