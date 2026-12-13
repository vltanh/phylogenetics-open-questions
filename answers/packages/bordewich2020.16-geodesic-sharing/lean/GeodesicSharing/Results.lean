module
public import GeodesicSharing.Defs
public noncomputable section

namespace GeodesicSharing
open scoped NNReal ENNReal

theorem decompose (X : Finset V) (d : Dist) (hd : validMetric X d) :
    opt d (pairs X) = ∑ c ∈ blocks d (underlying X d), opt d c := by
  sorry

theorem host_decompose (X : Finset V) (d : Dist) (hd : validMetric X d)
    (H : Network) (hr : realizes d (pairs X) H) :
    hostOpt H d (pairs X) = ∑ c ∈ blocks d (underlying X d), hostOpt H d c := by
  sorry

theorem median_survives (D : SplitData) (a b c : V)
    (ha : a ∈ D.X) (hb : b ∈ D.X) (hc : c ∈ D.X) : survives D (maj a b c) := by
  sorry

theorem surviving_dist (D : SplitData) (a b : V) (ha : survives D a) (hb : survives D b) :
    distIn (skeleton D) a b = (hamming D.w a b : ℝ≥0∞) := by
  sorry

theorem two_routes (D : SplitData) (p q : Pair) (hp : p ∈ pairs D.X) (hq : q ∈ pairs D.X)
    (hne : p ≠ q) : let d := hamming D.w
    hostOpt (skeleton D) d {p,q} = opt d {p,q} ∧
    opt d {p,q} = ↑(d p.1 p.2 + d q.1 q.2 - saving d p q) := by
  sorry

theorem common_pair (D : SplitData) (x : V) (Y : Finset V)
    (hx : x ∈ D.X) (hy : Y ⊆ D.X) (hn : Y.Nonempty) :
    ∃ i ∈ Y, ∃ j ∈ Y, commonBits D.coords x Y = delta x i ∩ delta x j := by
  sorry

theorem rooted_routes (D : SplitData) (x : V) (E : Finset Pair)
    (hx : x ∈ D.X) (he : E ⊆ pairs D.X) (hs : star x E) :
    hostOpt (skeleton D) (hamming D.w) E = opt (hamming D.w) E := by
  sorry

theorem skeleton_optimum (D : SplitData)
    (h : ∀ c ∈ blocks (hamming D.w) (underlying D.X (hamming D.w)),
      c.card ≤ 2 ∨ ∃ x ∈ D.X, star x c) :
    ∃ G ⊆ skeleton D, realizes (hamming D.w) (pairs D.X) G ∧
      len G = opt (hamming D.w) (pairs D.X) := by
  sorry

theorem local_size (X : Finset V) (d : Dist) (hd : validMetric X d)
    (E : Finset Pair) (he : E ⊆ pairs X) :
    ∃ G : Network, realizes d E G ∧ len G = opt d E ∧
      (vertices G).card ≤ 2 * E.card + 2 * E.card.choose 2 := by
  sorry

theorem star_hierarchy (D : SplitData) (x : V) (E : Finset Pair)
    (hx : x ∈ D.X) (he : E ⊆ pairs D.X) (hs : star x E) (hn : E.Nonempty) :
    opt (hamming D.w) E = sInf {s : ℝ≥0∞ | ∃ t : Hierarchy,
      properHierarchy t ∧ tips t = (terminals E).erase x ∧
        s = ↑(depth D x t + below D x t)} := by
  sorry

end GeodesicSharing
