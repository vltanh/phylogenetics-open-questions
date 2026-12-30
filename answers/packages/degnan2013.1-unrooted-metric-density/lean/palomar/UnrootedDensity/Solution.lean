module

public import UnrootedDensity.Main

@[expose] public section

namespace UnrootedDensityChallenge
noncomputable section
open UnrootedDensity MeasureTheory
open scoped ENNReal

theorem node_leaf_count (T : Shape) : nodeCount T + 1 = leafCount T := by
  exact UnrootedDensity.node_leaf_count T

theorem edge_node_count (T : Shape) : edgeCount T = 2 * nodeCount T := by
  exact UnrootedDensity.edge_node_count T

theorem unrooted_dimension (L R : Shape) :
    1 + edgeCount L + edgeCount R = 2 * leafCount (.fork L R) - 3 ∧
    nodeCount (.fork L R) + 1 = leafCount (.fork L R) := by
  exact UnrootedDensity.unrooted_dimension L R

theorem dimension_gap (L R : Shape) (hn : 3 ≤ leafCount (.fork L R)) :
    nodeCount (.fork L R) < 1 + edgeCount L + edgeCount R := by
  exact UnrootedDensity.dimension_gap L R hn

theorem decode_encode (T : Shape) (a : LeafValues T) (h : Heights T) :
    decode T a (encode T a h) = h := by
  exact UnrootedDensity.decode_encode T a h

theorem reroot_unroot (L R : Shape) (a : LeafValues (.fork L R))
    (h : Heights (.fork L R)) : reroot L R a (unroot L R a h) = h := by
  exact UnrootedDensity.reroot_unroot L R a h

theorem unroot_injective (L R : Shape) (a : LeafValues (.fork L R)) :
    Function.Injective (unroot L R a) := by
  exact UnrootedDensity.unroot_injective L R a

theorem correct_unroot (L R : Shape) (a : LeafValues (.fork L R))
    (h : Heights (.fork L R)) :
    correctUnrooted L R a (unroot L R a h) =
      unroot L R (zeroLeaves (.fork L R)) h := by
  exact UnrootedDensity.correct_unroot L R a h

theorem unaffine_affine (T : Shape) (r c h : Heights T) (hr : PositiveRates T r) :
    unaffine T r c (affine T r c h) = h := by
  exact UnrootedDensity.unaffine_affine T r c h hr

theorem rate_decode_chart (L R : Shape) (a : LeafValues (.fork L R))
    (r c h : Heights (.fork L R)) (hr : PositiveRates (.fork L R) r) :
    rateDecode L R a r c (rateChart L R a r c h) = h := by
  exact UnrootedDensity.rate_decode_chart L R a r c h hr

theorem rate_chart_injective (L R : Shape) (a : LeafValues (.fork L R))
    (r c : Heights (.fork L R)) (hr : PositiveRates (.fork L R) r) :
    Function.Injective (rateChart L R a r c) := by
  exact UnrootedDensity.rate_chart_injective L R a r c hr

theorem rate_product_pos (T : Shape) (r : Heights T) (hr : PositiveRates T r) :
    0 < rateProduct T r := by
  exact UnrootedDensity.rate_product_pos T r hr

theorem D_pos (T : Shape) : 0 < D T := by
  exact UnrootedDensity.D_pos T

theorem E_pos (T : Shape) : 0 < E T := by
  exact UnrootedDensity.E_pos T

theorem conductance_fork (L R : Shape) :
    conductance (.fork L R) =
      (conductance L + conductance R) / (1 + conductance L + conductance R) := by
  exact UnrootedDensity.conductance_fork L R

theorem stem_squares (T : Shape) (s : ℝ) (h : Heights T) :
    stemEnergy T s h = conductance T * s ^ 2 + stemResidual T s h := by
  exact UnrootedDensity.stem_squares T s h

theorem free_squares (L R : Shape) (h : Heights (.fork L R)) :
    freeEnergy (.fork L R) h =
      (conductance L + conductance R) * h.1 ^ 2 +
        stemResidual L h.1 h.2.1 + stemResidual R h.1 h.2.2 := by
  exact UnrootedDensity.free_squares L R h

theorem stem_pivot_product (T : Shape) : stemPivotProduct T = (E T : ℝ) := by
  exact UnrootedDensity.stem_pivot_product T

theorem free_pivot_product (T : Shape) : freePivotProduct T = (D T : ℝ) := by
  exact UnrootedDensity.free_pivot_product T

theorem encoded_energy (T : Shape) (h : Heights T) :
    squaredEdges T (encode T (zeroLeaves T) h) = freeEnergy T h := by
  exact UnrootedDensity.encoded_energy T h

theorem suppressed_energy (L R : Shape) (h : Heights (.fork L R)) :
    squaredUnrooted L R (unroot L R (zeroLeaves (.fork L R)) h) =
      4 * (h.1 - (top L (zeroLeaves L) h.2.1 +
          top R (zeroLeaves R) h.2.2) / 2) ^ 2 +
        freeEnergy L h.2.1 + freeEnergy R h.2.2 := by
  exact UnrootedDensity.suppressed_energy L R h

theorem suppressed_pivot_product (L R : Shape) :
    4 * freePivotProduct L * freePivotProduct R = 4 * (D L : ℝ) * (D R : ℝ) := by
  exact UnrootedDensity.suppressed_pivot_product L R

theorem jacobian_pos (L R : Shape) : 0 < jacobian L R := by
  exact UnrootedDensity.jacobian_pos L R

theorem jacobian_sq (L R : Shape) : jacobian L R ^ 2 = 4 * (D L : ℝ) * (D R : ℝ) := by
  exact UnrootedDensity.jacobian_sq L R

theorem cell_jacobian_pos (L R : Shape) (r : Heights (.fork L R))
    (hr : PositiveRates (.fork L R) r) : 0 < cellJacobian L R r := by
  exact UnrootedDensity.cell_jacobian_pos L R r hr

theorem gram_column_scaling {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix κ ι ℝ) (r : ι → ℝ) :
    ((A * Matrix.diagonal r).transpose * (A * Matrix.diagonal r)).det =
      (∏ i, r i) ^ 2 * (A.transpose * A).det := by
  exact UnrootedDensity.gram_column_scaling A r

theorem map_density_pullback {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (F : X → Y) (g : Y → ℝ≥0∞)
    (hF : Measurable F) (hg : Measurable g) :
    (μ.map F).withDensity g = (μ.withDensity (g ∘ F)).map F := by
  exact UnrootedDensity.map_density_pullback μ F g hF hg

theorem chart_density {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (F : X → Y) (B : Y → X) (f J : X → ℝ≥0∞)
    (hF : Measurable F) (hB : Measurable B) (hf : Measurable f) (hJ : Measurable J)
    (hBF : Function.LeftInverse B F)
    (hJ0 : ∀ x, J x ≠ 0) (hJTop : ∀ x, J x ≠ ∞) :
    ((μ.withDensity J).map F).withDensity (fun y => f (B y) / J (B y)) =
      (μ.withDensity f).map F := by
  exact UnrootedDensity.chart_density μ F B f J hF hB hf hJ hBF hJ0 hJTop

theorem tree_chart_density (L R : Shape) (a : LeafValues (.fork L R))
    (r c : Heights (.fork L R)) (hr : PositiveRates (.fork L R) r)
    (μ : Measure (Heights (.fork L R))) (f : Heights (.fork L R) → ℝ≥0∞)
    (hf : Measurable f) :
    ((μ.withDensity (fun _ => ENNReal.ofReal (cellJacobian L R r))).map
      (rateChart L R a r c)).withDensity
        (fun b => f (rateDecode L R a r c b) / ENNReal.ofReal (cellJacobian L R r)) =
      (μ.withDensity f).map (rateChart L R a r c) := by
  exact UnrootedDensity.tree_chart_density L R a r c hr μ f hf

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
  exact UnrootedDensity.finite_chart_sum s μ F B f J hF hB hf hJ hBF hJ0 hJTop

open scoped Matrix
open Matrix

theorem edge_matrix_energy (L R : Shape) (x : Nodes (.fork L R) → ℝ) :
    (edgeMatrix L R *ᵥ x) ⬝ᵥ (edgeMatrix L R *ᵥ x) =
      squaredUnrooted L R (unroot L R (zeroLeaves (.fork L R)) (coordinates (.fork L R) x)) := by
  exact UnrootedDensity.edge_matrix_energy L R x

theorem unrooted_gram_det (L R : Shape) :
    ((edgeMatrix L R)ᵀ * edgeMatrix L R).det = jacobian L R ^ 2 := by
  exact UnrootedDensity.unrooted_gram_det L R

theorem cell_gram_det (L R : Shape) (r : Heights (.fork L R)) :
    let A := edgeMatrix L R * diagonal (flatten (.fork L R) r)
    (Aᵀ * A).det = cellJacobian L R r ^ 2 := by
  exact UnrootedDensity.cell_gram_det L R r

theorem edge_offsets (T : Shape) (d : Edges T) (c : ℝ) :
    ∃ (a : LeafValues T) (z : Heights T), top T a z = c ∧ encode T a z = d := by
  exact UnrootedDensity.edge_offsets T d c

theorem overlay_density {I Y : Type*} [MeasurableSpace Y]
    (X : I → Type*) [∀ i, MeasurableSpace (X i)]
    (s : Finset I) (μ : ∀ i, Measure (X i)) (ν : Measure Y)
    (F : ∀ i, X i → Y) (B : ∀ i, Y → X i)
    (f J : ∀ i, X i → ℝ≥0∞) (U : I → Set Y)
    (hF : ∀ i, Measurable (F i)) (hB : ∀ i, Measurable (B i))
    (hf : ∀ i, Measurable (f i)) (hJ : ∀ i, Measurable (J i))
    (hBF : ∀ i, Function.LeftInverse (B i) (F i))
    (hJ0 : ∀ i x, J i x ≠ 0) (hJTop : ∀ i x, J i x ≠ ∞)
    (hU : ∀ i, MeasurableSet (U i))
    (area : ∀ i, ν.restrict (U i) = ((μ i).withDensity (J i)).map (F i)) :
    ν.withDensity (∑ i ∈ s, (U i).indicator
      (fun y => f i (B i y) / J i (B i y))) =
    ∑ i ∈ s, ((μ i).withDensity (f i)).map (F i) := by
  exact UnrootedDensity.overlay_density X s μ ν F B f J U hF hB hf hJ hBF hJ0 hJTop hU area

end
end UnrootedDensityChallenge
