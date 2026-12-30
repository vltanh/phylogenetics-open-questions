module

public import LocusQuartets.SpeciesBirthScores

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Species

open MeasureTheory ProbabilityTheory
open LocusQuartets.Frame (cross)

/-- Reports on histories outside the silent first-proposal experiment.
The clock row has one proposal and at least one ordinary clock point.
The remaining rows permit arbitrary nested births and losses. -/
structure Residual where
  clock : LocusQuartets.Draw (Report 1)
  later : ∀ k, LocusQuartets.Draw (Report (k+2))

variable {α : Type*} [DecidableEq α] [Finite α] {B : Full α}

namespace Clock

variable (p : Clock B) {f : Frame α} (hf : f.Shows B.topology)
  (agg : Bool) (d : Residual)

/-- The conditional contrast law for a fixed proposal count. -/
def row : ℕ → (ℝ → ℝ) → ℝ
  | 0 => B.ordinary f
  | 1 => p.oneRow hf agg d.clock
  | k+2 => fun F => (d.later k).run (fun r => F r.diff)

theorem row_law (k : ℕ) : ReportLaw k (p.row hf agg d k) := by
  match k with
  | 0 => exact B.ordinary_report f
  | 1 => exact p.one_report hf agg d.clock
  | k+2 => exact ⟨(d.later k).menu Report.pure,fun F => ((d.later k).report F).symm⟩

def family : Family := fun k => Classical.choose (p.row_law hf agg d k)

theorem run_eq (k : ℕ) (F : ℝ → ℝ) :
    (p.family hf agg d k).run F = p.row hf agg d k F :=
  Classical.choose_spec (p.row_law hf agg d k) F

theorem run_zero (F : ℝ → ℝ) : (p.family hf agg d 0).run F = B.ordinary f F :=
  p.run_eq hf agg d 0 F

theorem run_one (F : ℝ → ℝ) :
    (p.family hf agg d 1).run F = p.oneRow hf agg d.clock F :=
  p.run_eq hf agg d 1 F

/-- A normalized probability law on the contrast for each focal quartet. -/
theorem distribution : ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
    ∀ A : Set ℝ, MeasurableSet A →
      μ.real A = ∑' k, proposals p.load k * p.row hf agg d k (A.indicator 1) := by
  let b := p.family hf agg d
  refine ⟨_,b.probability p.load_ge,fun A hA => ?_⟩
  rw [b.probabilities p.load_ge hA]
  exact tsum_congr fun k => congrArg (fun v => proposals p.load k * v) (p.run_eq hf agg d k _)

theorem short (hn : 4 ≤ B.tree.tips.card) :
    Short agg p.exposure (min 1 (p.lower * B.minimumDuration hn)) (p.family hf agg d) :=
  B.short hn p.lower_pos.le (fun b hb => (p.rates b hb).1) f (p.run_zero hf agg d)
    (p.single hf agg d.clock (p.run_one hf agg d))

/-- The quadratic error bound uses only the physical rates, the root
height and the minimum unrooted internal edge duration. -/
theorem lower_bound (hn : 4 ≤ B.tree.tips.card)
    (hs : p.load ≤ 1/32) (hH : 2*p.lower*B.tree.height ≤ 1) :
    p.lower * B.minimumDuration hn / 4 -
        (16*p.rate*p.ordinary + 97*p.rate^2)*B.tree.height^2 <
      (p.family hf agg d).mean p.load := by
  have h₁ : p.lower * B.minimumDuration hn ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_left (B.minimum_le_height hn) p.lower_pos.le]
  have h := p.short hf agg d hn
  rw [min_eq_right h₁] at h
  have h₂ := h.reduced.bound p.load_ge hs p.exposure_ge
    (mul_pos p.lower_pos (B.minimumDuration_pos hn)) h₁
  suffices (16*p.rate*p.ordinary + 97*p.rate^2)*B.tree.height^2 =
      16*p.load*p.exposure + 97*p.load^2 by rw [this]; exact h₂
  unfold load exposure
  ring

theorem positive (hn : 4 ≤ B.tree.tips.card)
    (hs : p.load ≤ 1/32) (hH : 2*p.lower*B.tree.height ≤ 1)
    (hl : p.threshold * B.tree.height^2 ≤ B.minimumDuration hn) :
    0 < (p.family hf agg d).mean p.load :=
  (p.short hf agg d hn).positive p.load_ge hs p.exposure_ge
    (lt_min zero_lt_one (mul_pos p.lower_pos (B.minimumDuration_pos hn)))
    (min_le_left _ _) (p.required hn hH hl)

end Clock

omit [Finite α] in
theorem Full.has_frame (B : Full α) (hn : 4 ≤ B.tree.tips.card) :
    ∃ f : Frame α, f.Shows B.topology := by
  obtain ⟨A,_,hc⟩ := Finset.exists_subset_card_eq hn
  obtain ⟨x,y,z,w,hxy,hxz,hxw,hyz,hyw,hzw,_⟩ := Finset.card_eq_four.mp hc
  let f : Frame α := ⟨x,y,z,w,hxy,hzw,hxz,hxw,hyz,hyw⟩
  rcases f.one_of B.topology with h | h | h
  · exact ⟨_,h⟩
  · exact ⟨_,h⟩
  · exact ⟨_,h⟩

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A family supplies one proposal count and a joint vector of votes.
The hypotheses specify event probabilities within each count stratum.
They leave dependence between different quartets unrestricted. -/
structure Sample (p : Clock B) (agg : Bool) (μ : Measure Ω)
    (Y : Ω → Weights α) (K : Ω → ℕ) : Prop where
  count : Measurable K
  votes : ∀ A C, Measurable fun ω => Y ω A C
  rows : ∀ f : Frame α, ∀ hf : f.Shows B.topology, ∃ d, ∀ k (A : Set ℝ), MeasurableSet A →
    μ.real {ω | K ω = k ∧ f.weight (Y ω) - (cross f).weight (Y ω) ∈ A} =
      proposals p.load k * p.row hf agg d k (A.indicator 1)

namespace Sample

variable {p : Clock B} {agg : Bool} {μ : Measure Ω} {Y : Ω → Weights α} {K : Ω → ℕ}
    (h : Sample p agg μ Y K)

include h

theorem proposals (hn : 4 ≤ B.tree.tips.card) (k : ℕ) :
    μ.real {ω | K ω = k} = LocusQuartets.proposals p.load k := by
  obtain ⟨f,hf⟩ := B.has_frame hn
  obtain ⟨d,hd⟩ := h.rows f hf
  have he := hd k Set.univ MeasurableSet.univ
  simpa only [Set.mem_univ,and_true,Set.indicator_univ,← p.run_eq,Menu.one,mul_one] using he

variable [IsProbabilityMeasure μ]

theorem product (f : Frame α) (hf : f.Shows B.topology) :
    ∃ d, Replicates (Measure.infinitePi (fun _ : ℕ => μ))
      (difference (fun i ω => Y (ω i)) f) ((p.family hf agg d).events p.load) := by
  obtain ⟨d,hd⟩ := h.rows f hf
  let X (ω : Ω) := f.weight (Y ω) - (cross f).weight (Y ω)
  have hx : Measurable X := (h.votes _ _).sub (h.votes _ _)
  refine ⟨d,fun i => hx.comp (measurable_pi_apply i),?_,?_⟩
  · intro i A hA
    let S (k : ℕ) := {ω | K ω = k ∧ X ω ∈ A}
    have hdj : Pairwise (fun i j => Disjoint (S i) (S j)) :=
      fun _ _ h => Set.disjoint_left.mpr fun _ a b => h (a.1.symm.trans b.1)
    have hm : ∀ k, MeasurableSet (S k) :=
      fun k => (h.count (measurableSet_singleton k)).inter (hx hA)
    have he : X ⁻¹' A = ⋃ k, S k := by ext; simp [S]
    change ((Measure.infinitePi (fun _ : ℕ => μ))
      ((Function.eval i) ⁻¹' (X ⁻¹' A))).toReal = _
    rw [← Measure.map_apply (measurable_pi_apply i) (hx hA),
      Measure.infinitePi_map_eval,he,measure_iUnion hdj hm,
      ENNReal.tsum_toReal_eq (fun k => measure_ne_top μ (S k))]
    exact tsum_congr fun k => by rw [p.run_eq]; exact hd k A hA
  · have hi : iIndepFun (fun (i : ℕ) (ω : ℕ → Ω) => X (ω i))
        (Measure.infinitePi (fun _ : ℕ => μ)) :=
      iIndepFun_infinitePi (X := fun _ => X) (fun _ => hx)
    exact fun _ _ h => hi.indepFun h

theorem recovery (hn : 4 ≤ B.tree.tips.card)
    (hs : p.load ≤ 1/32) (hH : 2*p.lower*B.tree.height ≤ 1)
    (hl : p.threshold * B.tree.height^2 ≤ B.minimumDuration hn) :
    Selects (Measure.infinitePi (fun _ : ℕ => μ))
      (fun i ω => Y (ω i)) (fun U => U = B.topology) := by
  apply quadratic_recovery (agg := agg) p.load_ge hs p.exposure_ge
    (lt_min zero_lt_one (mul_pos p.lower_pos (B.minimumDuration_pos hn)))
    (min_le_left _ _) (p.required hn hH hl)
    (fun i A C => (h.votes A C).comp (measurable_pi_apply i))
  intro f hf
  obtain ⟨d,hd⟩ := h.product f hf
  exact ⟨_,p.short hf agg d hn,hd⟩

end Sample
end LocusQuartets.Species
