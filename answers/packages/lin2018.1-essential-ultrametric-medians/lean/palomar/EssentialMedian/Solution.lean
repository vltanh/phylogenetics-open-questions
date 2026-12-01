module

public import EssentialMedian.Main

@[expose] public section

namespace EssentialMedianChallenge

open EssentialMedian

variable {E I : Type*} [Fintype E] [Nonempty E] [Fintype I] [DecidableEq I]

theorem partition_gap (u x : E → ℝ) (label : E → I) (hs : Function.Surjective label)
    (hcard : 3 ≤ Fintype.card I) (ε : ℝ) :
    (Fintype.card I : ℝ) * ε + tropicalDist x u ≤ cost (blockSample u label ε) x := by
  exact EssentialMedian.partition_gap u x label hs hcard ε

theorem partition_median_iff (u x : E → ℝ) (label : E → I)
    (hs : Function.Surjective label) (hcard : 3 ≤ Fintype.card I)
    {ε : ℝ} (hε : 0 ≤ ε) :
    IsMedian (blockSample u label ε) x ↔ ProjectivelyEqual x u := by
  exact EssentialMedian.partition_median_iff u x label hs hcard hε

theorem partition_essential (u : E → ℝ) (label : E → I)
    (hs : Function.Surjective label) (hcard : 3 ≤ Fintype.card I)
    {ε : ℝ} (hε : 0 < ε) : Essential (blockSample u label ε) := by
  exact EssentialMedian.partition_essential u label hs hcard hε

theorem ultrametric_realization {α I : Type*} [Fintype α] [DecidableEq α]
    [Nonempty (TaxonPair α)] [Fintype I] [DecidableEq I]
    (u : TaxonPair α → ℝ) (hu : IsUltrametric u)
    (label : TaxonPair α → I) (hs : Function.Surjective label)
    (height : I → ℝ) (hheight : Function.Injective height)
    (hlevel : ∀ e, u e = height (label e)) (hcard : 3 ≤ Fintype.card I)
    {ε : ℝ} (hε : 0 < ε) (hsmall : ∀ e, ε < u e)
    (hgap : ∀ j k, height j < height k → ε < height k - height j) :
    (∀ i, IsUltrametric (blockSample u label ε i)) ∧
    (∀ i, SameDistanceOrder u (blockSample u label ε i)) ∧
    Essential (blockSample u label ε) ∧
    (∀ x, IsMedian (blockSample u label ε) x ↔ ProjectivelyEqual x u) ∧
    (∀ x, (Fintype.card I : ℝ) * ε + tropicalDist x u ≤
      cost (blockSample u label ε) x) := by
  exact EssentialMedian.ultrametric_realization u hu label hs height hheight hlevel hcard hε hsmall hgap

theorem median_stability (u x : E → ℝ) (label : E → I)
    (hs : Function.Surjective label) (hcard : 3 ≤ Fintype.card I)
    {ε : ℝ} (hε : 0 ≤ ε) (w : I → E → ℝ) (η : ℝ)
    (hx : cost w x ≤ cost w u + η) :
    tropicalDist x u ≤ η + 2 * ∑ i, tropicalDist (blockSample u label ε i) (w i) := by
  exact EssentialMedian.median_stability u x label hs hcard hε w η hx

theorem four_counterexample :
    (∀ i, IsUltrametric (fourSample i)) ∧
    (∀ i, SameDistanceOrder fourCenter (fourSample i)) ∧
    Essential fourSample ∧
    (∀ x, IsMedian fourSample x ↔ ProjectivelyEqual x fourCenter) ∧
    ¬ ProjectivelyEqual fourCenter (fun _ => 1) := by
  exact EssentialMedian.four_counterexample

end EssentialMedianChallenge
