module
public import GeodesicSharing.Results
public section

namespace GeodesicSharingChallenge
open scoped NNReal ENNReal
open GeodesicSharing

theorem decompose (X : Finset V) (d : Dist) (hd : validMetric X d) :
    opt d (pairs X) = ∑ c ∈ blocks d (underlying X d), opt d c :=
  GeodesicSharing.decompose X d hd

theorem host_decompose (X : Finset V) (d : Dist) (hd : validMetric X d)
    (H : Network) (hr : realizes d (pairs X) H) :
    hostOpt H d (pairs X) = ∑ c ∈ blocks d (underlying X d), hostOpt H d c :=
  GeodesicSharing.host_decompose X d hd H hr

theorem median_survives (D : SplitData) (a b c : V)
    (ha : a ∈ D.X) (hb : b ∈ D.X) (hc : c ∈ D.X) : survives D (maj a b c) :=
  GeodesicSharing.median_survives D a b c ha hb hc

theorem surviving_dist (D : SplitData) (a b : V) (ha : survives D a) (hb : survives D b) :
    distIn (skeleton D) a b = (hamming D.w a b : ℝ≥0∞) :=
  GeodesicSharing.surviving_dist D a b ha hb

theorem two_routes (D : SplitData) (p q : Pair) (hp : p ∈ pairs D.X) (hq : q ∈ pairs D.X)
    (hne : p ≠ q) : let d := hamming D.w
    hostOpt (skeleton D) d {p,q} = opt d {p,q} ∧
    opt d {p,q} = ↑(d p.1 p.2 + d q.1 q.2 - saving d p q) :=
  GeodesicSharing.two_routes D p q hp hq hne

theorem common_pair (D : SplitData) (x : V) (Y : Finset V)
    (hx : x ∈ D.X) (hy : Y ⊆ D.X) (hn : Y.Nonempty) :
    ∃ i ∈ Y, ∃ j ∈ Y, commonBits D.coords x Y = delta x i ∩ delta x j :=
  GeodesicSharing.common_pair D x Y hx hy hn

theorem rooted_routes (D : SplitData) (x : V) (E : Finset Pair)
    (hx : x ∈ D.X) (he : E ⊆ pairs D.X) (hs : star x E) :
    hostOpt (skeleton D) (hamming D.w) E = opt (hamming D.w) E :=
  GeodesicSharing.rooted_routes D x E hx he hs

theorem skeleton_optimum (D : SplitData)
    (h : ∀ c ∈ blocks (hamming D.w) (underlying D.X (hamming D.w)),
      c.card ≤ 2 ∨ ∃ x ∈ D.X, star x c) :
    ∃ G ⊆ skeleton D, realizes (hamming D.w) (pairs D.X) G ∧
      len G = opt (hamming D.w) (pairs D.X) :=
  GeodesicSharing.skeleton_optimum D h

theorem local_size (X : Finset V) (d : Dist) (hd : validMetric X d)
    (E : Finset Pair) (he : E ⊆ pairs X) :
    ∃ G : Network, realizes d E G ∧ len G = opt d E ∧
      (vertices G).card ≤ 2 * E.card + 2 * E.card.choose 2 :=
  GeodesicSharing.local_size X d hd E he

theorem star_hierarchy (D : SplitData) (x : V) (E : Finset Pair)
    (hx : x ∈ D.X) (he : E ⊆ pairs D.X) (hs : star x E) (hn : E.Nonempty) :
    opt (hamming D.w) E = sInf {s : ℝ≥0∞ | ∃ t : Hierarchy,
      properHierarchy t ∧ tips t = (terminals E).erase x ∧
        s = ↑(depth D x t + below D x t)} :=
  GeodesicSharing.star_hierarchy D x E hx he hs hn

theorem load_lower (d : Dist) (E : Finset Pair) (k : doubleLoad d E) :
    ↑(total d E / 2) ≤ opt d E :=
  GeodesicSharing.load_lower d E k

theorem triangle_optimum (D : SplitData) (E : Finset Pair)
    (t : tiled D.X E) (h : doubleLoad (hamming D.w) E) :
    let d := hamming D.w
    hostOpt (skeleton D) d E = opt d E ∧ opt d E = ↑(total d E / 2) :=
  GeodesicSharing.triangle_optimum D E t h

theorem octahedron (D : SplitData) (v : V) (s : v ⊆ D.coords) (o : Oct D v D.coords) :
    let d := hamming D.w
    ∃ G ⊆ skeleton D, realizes d (pairs D.X) G ∧ len G = opt d (pairs D.X) ∧
      len G = ↑(total d (swaps D v) / 2) :=
  GeodesicSharing.octahedron D v s o

theorem extended_optimum (D : SplitData)
    (h : ∀ c ∈ blocks (hamming D.w) (underlying D.X (hamming D.w)),
      (c.card ≤ 2 ∨ ∃ x ∈ D.X, star x c) ∨
      (tiled D.X c ∧ doubleLoad (hamming D.w) c)) :
    ∃ G ⊆ skeleton D, realizes (hamming D.w) (pairs D.X) G ∧
      len G = opt (hamming D.w) (pairs D.X) :=
  GeodesicSharing.extended_optimum D h

end GeodesicSharingChallenge
