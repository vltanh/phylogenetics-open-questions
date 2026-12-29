module

public import SequenceQuartets.Marker
public import SequenceQuartets.Consistency

@[expose] public section

open Filter Finset
open scoped BigOperators Classical Topology
noncomputable section

namespace SequenceQuartets

open Phylogenetics Phylogenetics.RootedNetwork Phylogenetics.NMSC
open PhyloNetwork PhyloNetwork.Level1 Nanuq

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
variable {N : RootedNetwork V E X}

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {P : Measure Ω} [IsProbabilityMeasure P]
variable {u v : X → ℝ} {θ : N.ParentChoice × V → ℝ} {w : I → ℝ} {Y : I → Ω → X → Bool}

private theorem marker_bracket (h : Rates u v) (hp : ∀ d, 0 < θ d) (ht : ∑ d, θ d = 1)
    {S : X → X → X → ℝ} {r : ℝ} (ha : Accurate r S (markerMean N θ u v))
    (Q : Finset X) (hq : Q.card = 2) (c : X) (hc : c ∉ Q) :
    (markerCall r S Q c → supports N Q c) ∧
    (supports N Q c → markerCall (-r) S Q c) ∧
    (markerMargin N θ u v r → supports N Q c → markerCall r S Q c) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨a,b,rfl,hs⟩
    have hab : a ≠ b := by intro h; subst b; simp at hq
    simp only [mem_insert,mem_singleton,not_or] at hc
    have hm := marker_mean h hp ht a b c hab (Ne.symm hc.1) (Ne.symm hc.2)
    exact (marker_signal h hp a b c).mp (by linarith [(abs_le.mp (ha a b c)).2])
  · obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hq
    simp only [mem_insert,mem_singleton,not_or] at hc
    have hm := marker_mean h hp ht a b c hab (Ne.symm hc.1) (Ne.symm hc.2)
    have he := (abs_le.mp (ha a b c)).1
    constructor
    · exact fun hs => ⟨a,b,rfl,by linarith [(marker_signal h hp a b c).mpr hs]⟩
    · exact fun hg hs => ⟨a,b,rfl,by linarith [hg a b c hab (Ne.symm hc.1) (Ne.symm hc.2) hs]⟩

theorem marker_decode (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
    (hX : 4 ≤ Fintype.card X) (h : Rates u v) (hp : ∀ d, 0 < θ d) (ht : ∑ d, θ d = 1)
    {S : X → X → X → ℝ} {r : ℝ} (ha : Accurate r S (markerMean N θ u v)) :
    (∀ q : Finset X, q.card = 4 →
      admissible (markerCall r S) (markerCall (-r) S) q (networkClass N q)) ∧
    (markerMargin N θ u v r → Recovered hN hX (resolve (markerCall r S))) := by
  have hh := marker_bracket h hp ht ha
  refine ⟨fun _ hq => bracket_to_quartet hN hBin hLevel (fun Q hQ c hc =>
    ⟨(hh Q hQ c hc).1,(hh Q hQ c hc).2.1⟩) hq, fun hg => ?_⟩
  exact pipeline hN hBin hLevel hX _ fun Q hQ c hc =>
    ⟨(hh Q hQ c hc).1,(hh Q hQ c hc).2.2 hg⟩

theorem marker_finite (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
    (hX : 4 ≤ Fintype.card X) (sample : MarkerSample P N θ u v Y)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (r : ℝ) (hr : 0 ≤ r) :
    P.real {z | let S := estimate w (markerData u v Y) z
      ¬ ((∀ q : Finset X, q.card = 4 →
        admissible (markerCall r S) (markerCall (-r) S) q (networkClass N q)) ∧
      (markerMargin N θ u v r → Recovered hN hX (resolve (markerCall r S))))} ≤ risk X X w r := by
  refine (measureReal_mono ?_).trans (uniform_error (marker_sampling sample hw hw1) r hr)
  exact fun _ hf ha => hf (marker_decode hN hBin hLevel hX sample.rates sample.positive sample.unit ha)

theorem marker_eventual (h : Rates u v) (hp : ∀ d, 0 < θ d)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) :
    ∀ᶠ n in atTop, markerMargin N θ u v (r n) := by
  unfold markerMargin
  simp only [eventually_all]
  intro a b c _ _ _ hs
  have hm := (marker_signal h hp a b c).mpr hs
  exact (hr.const_mul 4).eventually_lt_const (by simpa using hm)

theorem marker_consistency (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
    (hX : 4 ≤ Fintype.card X)
    {B K : ℕ → Type*} [∀ n, MeasurableSpace (B n)] [∀ n, Fintype (K n)]
    (μ : ∀ n, Measure (B n)) [∀ n, IsProbabilityMeasure (μ n)]
    (Z : ∀ n, K n → B n → X → Bool) (sample : ∀ n, MarkerSample (μ n) N θ u v (Z n))
    (α : ∀ n, K n → ℝ) (hα : ∀ n i, 0 ≤ α n i) (hα1 : ∀ n, ∑ i, α n i = 1)
    (hu : Tendsto (fun n => scale (α n)) atTop (𝓝 0)) :
    Tendsto (fun n => (μ n).real {z | ¬ Recovered hN hX
      (resolve (markerCall (shrinking (α n)) (estimate (α n) (markerData u v (Z n)) z)))})
      atTop (𝓝 0) := by
  obtain ⟨hr,hlim⟩ := shrinking_risk X X (fun n =>
    scale_positive (marker_sampling (sample n) (hα n) (hα1 n))) hu
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hlim
  refine (marker_eventual (sample 0).rates (sample 0).positive hr).mono fun n hn => ?_
  refine (measureReal_mono ?_).trans
    (marker_finite hN hBin hLevel hX (sample n) (hα n) (hα1 n) _ (Real.sqrt_nonneg _))
  exact fun _ hf ha => hf (ha.2 hn)

end SequenceQuartets
