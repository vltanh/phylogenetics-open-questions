import TimeTreeLimit.UnitGrid
import TimeTreeLimit.Quotient
import TimeTreeLimit.Sharp
import TimeTreeLimit.Height

/-! Headline statements with only the literal published unit-move minimum as
the external source premise. All new metric and approximation steps are proved. -/
namespace TimeTreeLimit

noncomputable section

theorem ranked_l1_from_unit {N : ℕ} {c d : RankedChamber N}
    (es : List (Event N))
    (source : ∀ p q : IClock N, IValid p → IValid q →
      UnitGridMinimum ChamberAdj (c,p) (d,q)
        ((execute 1 es (embed 1 p) (embed 1 q)).2))
    {u v : Clock N} (hu : Cone u) (hv : Cone v) :
    distance ChamberAdj l1 (c,u) (d,v) = value es u v :=
  distance_eq_value_from_unit es source hu hv

theorem exact_scaled_decomposition {N : ℕ} {c d : RankedChamber N}
    (es : List (Event N))
    (source : ∀ p q : IClock N, IValid p → IValid q →
      UnitGridMinimum ChamberAdj (c,p) (d,q)
        ((execute 1 es (embed 1 p) (embed 1 q)).2))
    {δ : ℝ} (hδ : 0 ≤ δ) {p q : IClock N} (hp : IValid p) (hq : IValid q) :
    δ*(execute 1 es (embed 1 p) (embed 1 q)).2 =
      distance ChamberAdj l1 (c,slack δ p) (d,slack δ q)+δ*(crossings es:ℝ) := by
  rw [scaled_grid_program hδ,
    ← ranked_l1_from_unit es source (slack_cone hδ hp) (slack_cone hδ hq)]

theorem ranked_corrected_grid_error {N : ℕ} {c d : RankedChamber N}
    (es : List (Event N))
    (source : ∀ p q : IClock N, IValid p → IValid q →
      UnitGridMinimum ChamberAdj (c,p) (d,q)
        ((execute 1 es (embed 1 p) (embed 1 q)).2))
    {u v : Clock N} (hu : Cone u) (hv : Cone v) {δ : ℝ} (hδ : 0 < δ) :
    |δ*gridValue es δ u v-δ*(crossings es:ℝ)-
      distance ChamberAdj l1 (c,u) (d,v)| ≤ (N:ℝ)*δ := by
  apply corrected_grid_error es _ hu hv hδ
  intro p q hp hq
  exact grid_minimum_iff_unit_minimum.mpr (source p q hp hq)

theorem ranked_euclidean_certificate {N : ℕ} (hN : 0 < N)
    {c d : RankedChamber N} (es : List (Event N))
    (source : ∀ p q : IClock N, IValid p → IValid q →
      UnitGridMinimum ChamberAdj (c,p) (d,q)
        ((execute 1 es (embed 1 p) (embed 1 q)).2))
    {u v : Clock N} (hu : Cone u) (hv : Cone v) :
    value es u v / Real.sqrt N ≤ distance ChamberAdj l2 (c,u) (d,v) ∧
      distance ChamberAdj l2 (c,u) (d,v) ≤ value es u v := by
  apply euclidean_value_certificate hN es _ hu hv
  intro p q hp hq
  exact grid_minimum_iff_unit_minimum.mpr (source p q hp hq)

end

end TimeTreeLimit
