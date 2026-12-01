module

public import EssentialMedian.Example
public import EssentialMedian.Stability


@[expose] public section

/-! Main all-taxon realization theorem. -/
namespace EssentialMedian

/-- Every positive ultrametric with at least three distance levels is the unique ambient
tropical median of an essential sample of ultrametrics with exactly the same distance order. -/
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
  exact ⟨block_is_ultrametric u hu label height hheight hlevel hε.le hsmall hgap,
    block_same_order u label height hheight hlevel hε.le hgap,
    partition_essential u label hs hcard hε,
    fun x => partition_median_iff u x label hs hcard hε.le,
    fun x => partition_gap u x label hs hcard ε⟩

end EssentialMedian
