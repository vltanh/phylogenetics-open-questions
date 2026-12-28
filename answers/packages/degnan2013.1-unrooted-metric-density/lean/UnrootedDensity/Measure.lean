import UnrootedDensity.Geometry

namespace UnrootedDensity
noncomputable section
open MeasureTheory
open scoped ENNReal

@[fun_prop] theorem measurable_top (T : Shape) (a : LeafValues T) :
    Measurable (top T a) := by
  cases T with
  | leaf => exact measurable_const
  | fork L R => exact measurable_fst

@[fun_prop] theorem measurable_encode (T : Shape) (a : LeafValues T) :
    Measurable (encode T a) := by
  induction T with
  | leaf => exact measurable_const
  | fork L R hL hR =>
      change Measurable (fun h : ℝ × (Heights L × Heights R) =>
        ((h.1 - top L a.1 h.2.1, encode L a.1 h.2.1),
         (h.1 - top R a.2 h.2.2, encode R a.2 h.2.2)))
      fun_prop

@[fun_prop] theorem measurable_decode (T : Shape) (a : LeafValues T) :
    Measurable (decode T a) := by
  induction T with
  | leaf => exact measurable_const
  | fork L R hL hR =>
      change Measurable (fun b : (ℝ × Edges L) × (ℝ × Edges R) =>
        (b.1.1 + top L a.1 (decode L a.1 b.1.2),
         decode L a.1 b.1.2, decode R a.2 b.2.2))
      fun_prop

@[fun_prop] theorem measurable_unroot (L R : Shape) (a : LeafValues (.fork L R)) :
    Measurable (unroot L R a) := by
  unfold unroot
  fun_prop

@[fun_prop] theorem measurable_reroot (L R : Shape) (a : LeafValues (.fork L R)) :
    Measurable (reroot L R a) := by
  unfold reroot
  fun_prop

@[fun_prop] theorem measurable_affine (T : Shape) (r c : Heights T) :
    Measurable (affine T r c) := by
  induction T with
  | leaf => exact measurable_const
  | fork L R hL hR =>
      change Measurable (fun h : ℝ × (Heights L × Heights R) =>
        (r.1 * h.1 + c.1,
         affine L r.2.1 c.2.1 h.2.1, affine R r.2.2 c.2.2 h.2.2))
      fun_prop

@[fun_prop] theorem measurable_unaffine (T : Shape) (r c : Heights T) :
    Measurable (unaffine T r c) := by
  induction T with
  | leaf => exact measurable_const
  | fork L R hL hR =>
      change Measurable (fun h : ℝ × (Heights L × Heights R) =>
        ((h.1 - c.1) / r.1,
         unaffine L r.2.1 c.2.1 h.2.1, unaffine R r.2.2 c.2.2 h.2.2))
      fun_prop

@[fun_prop] theorem measurable_rateChart (L R : Shape)
    (a : LeafValues (.fork L R)) (r c : Heights (.fork L R)) :
    Measurable (rateChart L R a r c) := by
  unfold rateChart
  fun_prop

@[fun_prop] theorem measurable_rateDecode (L R : Shape)
    (a : LeafValues (.fork L R)) (r c : Heights (.fork L R)) :
    Measurable (rateDecode L R a r c) := by
  unfold rateDecode
  fun_prop

/-- A measure identity, not merely an equality of density expressions. -/
theorem map_density_pullback {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (F : X → Y) (g : Y → ℝ≥0∞)
    (hF : Measurable F) (hg : Measurable g) :
    (μ.map F).withDensity g = (μ.withDensity (g ∘ F)).map F := by
  apply Measure.ext
  intro s hs
  rw [withDensity_apply _ hs, Measure.restrict_map hF hs,
    lintegral_map hg hF, Measure.map_apply hF hs,
    withDensity_apply _ (hF hs)] <;> rfl

/-- Change of reference measure for an explicit injective chart. `J` is a
positive finite volume factor. Choosing `μ` as event-time Lebesgue measure
restricted to a history cell gives the application in the paper. -/
theorem chart_density {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (F : X → Y) (B : Y → X) (f J : X → ℝ≥0∞)
    (hF : Measurable F) (hB : Measurable B) (hf : Measurable f) (hJ : Measurable J)
    (hBF : Function.LeftInverse B F)
    (hJ0 : ∀ x, J x ≠ 0) (hJTop : ∀ x, J x ≠ ∞) :
    ((μ.withDensity J).map F).withDensity (fun y => f (B y) / J (B y)) =
      (μ.withDensity f).map F := by
  have hg : Measurable (fun y => f (B y) / J (B y)) :=
    (hf.comp hB).div (hJ.comp hB)
  rw [map_density_pullback (μ.withDensity J) F _ hF hg,
    ← withDensity_mul μ hJ (hg.comp hF)]
  have hw : J * ((fun y => f (B y) / J (B y)) ∘ F) = f := by
    funext x
    simp only [Pi.mul_apply, Function.comp_apply, hBF x]
    calc
      J x * (f x / J x) = f x * (J x * (J x)⁻¹) := by
        rw [div_eq_mul_inv]
        ac_rfl
      _ = f x := by rw [ENNReal.mul_inv_cancel (hJ0 x) (hJTop x), mul_one]
  rw [hw]

/-- The exact cell-wise density identity for the actual rate-scaled,
root-suppressed tree map and its explicit inverse. The probability-space
construction of the MSC and identification of this reference with Hausdorff
measure are separately cited mathematical inputs, not concealed hypotheses. -/
theorem tree_chart_density (L R : Shape) (a : LeafValues (.fork L R))
    (r c : Heights (.fork L R)) (hr : PositiveRates (.fork L R) r)
    (μ : Measure (Heights (.fork L R))) (f : Heights (.fork L R) → ℝ≥0∞)
    (hf : Measurable f) :
    ((μ.withDensity (fun _ => ENNReal.ofReal (cellJacobian L R r))).map
      (rateChart L R a r c)).withDensity
        (fun b => f (rateDecode L R a r c b) / ENNReal.ofReal (cellJacobian L R r)) =
      (μ.withDensity f).map (rateChart L R a r c) := by
  apply chart_density μ (rateChart L R a r c) (rateDecode L R a r c)
    f (fun _ => ENNReal.ofReal (cellJacobian L R r))
  · exact measurable_rateChart _ _ _ _ _
  · exact measurable_rateDecode _ _ _ _ _
  · exact hf
  · exact measurable_const
  · intro h
    exact rate_decode_chart L R a r c h hr
  · intro h
    exact ne_of_gt (ENNReal.ofReal_pos.2 (cell_jacobian_pos L R r hr))
  · intro h
    exact ENNReal.ofReal_ne_top

/-- Addition over any finite cell family preserves the exact law identity.
This statement deliberately sums measures; it never double-counts overlapping
strata by casually summing densities relative to an unspecified measure. -/
theorem finite_chart_sum {I X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (s : Finset I) (μ : I → Measure X) (F : I → X → Y) (B : I → Y → X)
    (f J : I → X → ℝ≥0∞)
    (hF : ∀ i ∈ s, Measurable (F i)) (hB : ∀ i ∈ s, Measurable (B i))
    (hf : ∀ i ∈ s, Measurable (f i)) (hJ : ∀ i ∈ s, Measurable (J i))
    (hBF : ∀ i ∈ s, Function.LeftInverse (B i) (F i))
    (hJ0 : ∀ i ∈ s, ∀ x, J i x ≠ 0) (hJTop : ∀ i ∈ s, ∀ x, J i x ≠ ∞) :
    (∑ i ∈ s, (((μ i).withDensity (J i)).map (F i)).withDensity
        (fun y => f i (B i y) / J i (B i y))) =
      ∑ i ∈ s, ((μ i).withDensity (f i)).map (F i) := by
  apply Finset.sum_congr rfl
  intro i hi
  exact chart_density (μ i) (F i) (B i) (f i) (J i)
    (hF i hi) (hB i hi) (hf i hi) (hJ i hi) (hBF i hi) (hJ0 i hi) (hJTop i hi)

end
end UnrootedDensity
