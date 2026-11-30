module

public import TripletRealization.Main

/-! Exact challenge statements, proved using the source-reviewed library.
Lean elaboration and kernel verification have not been run. -/

@[expose] public section

namespace TripletRealizationChallenge

open TripletRealization
open scoped BigOperators

theorem certificate_twoConnected {n : ℕ} {G : Graph n}
    (hn : 3 ≤ n) (hs : Simple G) {c : DeletionCertificate n}
    (hc : CertificateValid G c) : TwoConnected G := by
  exact TripletRealization.certificate_twoConnected hn hs hc

theorem shape_count (T : BinaryShape) : T.inner + 1 = T.leaves := by
  exact TripletRealization.shape_count T

theorem no_cover_by_cardinality {n : ℕ} {G : Graph n}
    (hcount : (triangles G).card + 2 < n) (T : BinaryShape)
    (hsize : T.leaves + 1 = n)
    (median : {t // t ∈ triangles G} → Fin T.inner) :
    ¬ Function.Surjective median := by
  exact TripletRealization.no_cover_by_cardinality hcount T hsize median

theorem no_local_injection {n : ℕ} (F : Finset (Triple n))
    (hbad : (unionVertices F).card < F.card + 2)
    (T : BinaryShape) (hsize : T.leaves + 1 = (unionVertices F).card)
    (median : {t // t ∈ F} → Fin T.inner) :
    ¬ Function.Injective median := by
  exact TripletRealization.no_local_injection F hbad T hsize median

theorem hall_iff_pair_deleted {n : ℕ} {G : Graph n}
    {C : Finset (Triple n)} (hC : C ⊆ triangles G) :
    HallSurplusTwo C ↔ PairDeletedHall C := by
  exact TripletRealization.hall_iff_pair_deleted hC

theorem decomposition_count {m q e : ℕ} {sizes : Fin m → ℕ}
    (hsize : ∀ i, 2 ≤ sizes i)
    (hq : q = ∑ i, (sizes i - 2))
    (he : e = ∑ i, (2 * sizes i - 3)) :
    e = 2 * q + m := by
  exact TripletRealization.decomposition_count hsize hq he

theorem necklace_count_gap (m : ℕ) (hm : 4 ≤ m) :
    m + 2 < 2 * m ∧ 3 * m ≠ 2 * (2 * m) - 4 + m := by
  exact TripletRealization.necklace_count_gap m hm

theorem eight_vertex_obstruction :
    Simple graph8 ∧ TwoConnected graph8 ∧ TriangularDecomposition graph8 ∧
    ∀ T : BinaryShape, T.leaves + 1 = 8 →
      ∀ median : {t // t ∈ triangles graph8} → Fin T.inner,
        ¬ Function.Surjective median := by
  exact TripletRealization.eight_vertex_obstruction

theorem repaired_count_obstruction :
    Simple graph21 ∧ TwoConnected graph21 ∧ TriangularDecomposition graph21 ∧
    (triangles graph21).card = 21 - 2 ∧
    ¬ HallSurplusTwo (triangles graph21) := by
  exact TripletRealization.repaired_count_obstruction

theorem repaired_local_capacity :
    ∀ T : BinaryShape, T.leaves + 1 = 15 →
      ∀ median : {t // t ∈ obstruction21} → Fin T.inner,
        ¬ Function.Injective median := by
  exact TripletRealization.repaired_local_capacity

theorem repaired_no_realization (R : Graph 21 → Prop)
    (hmedian : MedianHallPrinciple R) : ¬ R graph21 := by
  exact TripletRealization.repaired_no_realization R hmedian

theorem repaired_matching_obstruction :
    ¬ PairDeletedHall (triangles graph21) := by
  exact TripletRealization.repaired_matching_obstruction

end TripletRealizationChallenge
