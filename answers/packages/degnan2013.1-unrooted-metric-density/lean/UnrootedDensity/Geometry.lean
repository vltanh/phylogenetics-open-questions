module

public import UnrootedDensity.Defs

@[expose] public section

/-! Geometry of the root-suppression chart and its normalization. -/
namespace UnrootedDensity
noncomputable section

theorem node_leaf_count (T : Shape) : nodeCount T + 1 = leafCount T := by
  induction T with
  | leaf => rfl
  | fork L R hL hR => simp only [nodeCount, leafCount]; omega

theorem edge_node_count (T : Shape) : edgeCount T = 2 * nodeCount T := by
  induction T with
  | leaf => rfl
  | fork L R hL hR => simp only [edgeCount, nodeCount, hL, hR]; omega

theorem unrooted_dimension (L R : Shape) :
    1 + edgeCount L + edgeCount R = 2 * leafCount (.fork L R) - 3 ∧
    nodeCount (.fork L R) + 1 = leafCount (.fork L R) := by
  have hL := node_leaf_count L
  have hR := node_leaf_count R
  constructor
  · simp only [edge_node_count, leafCount]; omega
  · exact node_leaf_count _

theorem dimension_gap (L R : Shape) (hn : 3 ≤ leafCount (.fork L R)) :
    nodeCount (.fork L R) < 1 + edgeCount L + edgeCount R := by
  have hd := unrooted_dimension L R
  omega

theorem decode_encode (T : Shape) (a : LeafValues T) (h : Heights T) :
    decode T a (encode T a h) = h := by
  induction T with
  | leaf => cases h; rfl
  | fork L R hL hR =>
      rcases a with ⟨aL, aR⟩
      rcases h with ⟨x, hL', hR'⟩
      simp [encode, decode, hL, hR]; rfl

theorem reroot_unroot (L R : Shape) (a : LeafValues (.fork L R))
    (h : Heights (.fork L R)) : reroot L R a (unroot L R a h) = h := by
  rcases a with ⟨aL, aR⟩
  rcases h with ⟨x, hL, hR⟩
  simp only [unroot, reroot, decode_encode]
  congr 1
  ring

theorem unroot_injective (L R : Shape) (a : LeafValues (.fork L R)) :
    Function.Injective (unroot L R a) := by
  have leftInverse : Function.LeftInverse (reroot L R a) (unroot L R a) := reroot_unroot L R a
  exact leftInverse.injective

theorem top_offset (T : Shape) (a : LeafValues T) (h : Heights T) :
    top T a h = top T (zeroLeaves T) h + topOffset T a := by
  cases T with
  | leaf =>
      have leafOffset (x : ℝ) : x = 0 + x := (zero_add x).symm
      exact leafOffset a
  | fork L R => simp [top, topOffset]

theorem correct_encode (T : Shape) (a : LeafValues T) (h : Heights T) :
    correct T a (encode T a h) = encode T (zeroLeaves T) h := by
  induction T with
  | leaf => rfl
  | fork L R hL hR =>
      rcases a with ⟨aL, aR⟩
      rcases h with ⟨x, hL', hR'⟩
      simp only [encode, correct, zeroLeaves, hL, hR]
      rw [top_offset L aL hL', top_offset R aR hR']
      congr 2 <;> ring

theorem correct_unroot (L R : Shape) (a : LeafValues (.fork L R))
    (h : Heights (.fork L R)) :
    correctUnrooted L R a (unroot L R a h) =
      unroot L R (zeroLeaves (.fork L R)) h := by
  rcases a with ⟨aL, aR⟩
  rcases h with ⟨x, hL, hR⟩
  simp only [correctUnrooted, unroot, correct_encode, zeroLeaves]
  rw [top_offset L aL hL, top_offset R aR hR]
  congr 1
  ring

theorem unaffine_affine (T : Shape) (r c h : Heights T) (hr : PositiveRates T r) :
    unaffine T r c (affine T r c h) = h := by
  induction T with
  | leaf => cases h; rfl
  | fork L R hL hR =>
      rcases r with ⟨r0, rL, rR⟩
      rcases c with ⟨c0, cL, cR⟩
      rcases h with ⟨x, xL, xR⟩
      rcases hr with ⟨hr0, hrL, hrR⟩
      simp only [affine, unaffine, hL rL cL xL hrL, hR rR cR xR hrR]
      congr 1
      field_simp [ne_of_gt hr0]; ring

theorem rate_decode_chart (L R : Shape) (a : LeafValues (.fork L R))
    (r c h : Heights (.fork L R)) (hr : PositiveRates (.fork L R) r) :
    rateDecode L R a r c (rateChart L R a r c h) = h := by
  simp only [rateDecode, rateChart, reroot_unroot]
  exact unaffine_affine _ r c h hr

theorem rate_chart_injective (L R : Shape) (a : LeafValues (.fork L R))
    (r c : Heights (.fork L R)) (hr : PositiveRates (.fork L R) r) :
    Function.Injective (rateChart L R a r c) := by
  have leftInverse : Function.LeftInverse (rateDecode L R a r c) (rateChart L R a r c) :=
    fun h => rate_decode_chart L R a r c h hr
  exact leftInverse.injective

theorem rate_product_pos (T : Shape) (r : Heights T) (hr : PositiveRates T r) :
    0 < rateProduct T r := by
  induction T with
  | leaf => norm_num [rateProduct]
  | fork L R hL hR =>
      exact mul_pos (mul_pos hr.1 (hL _ hr.2.1)) (hR _ hr.2.2)

theorem D_pos (T : Shape) : 0 < D T := by
  have h : ∀ T, 0 < (DE T).1 ∧ 0 < (DE T).2 := by
    intro T
    induction T with
    | leaf => norm_num [DE]
    | fork L R hL hR =>
        dsimp only [DE]
        have hd : 0 < (DE L).1 * (DE R).2 + (DE L).2 * (DE R).1 :=
          Nat.add_pos_left (Nat.mul_pos hL.1 hR.2) _
        exact ⟨hd, Nat.add_pos_left hd _⟩
  exact (h T).1

theorem E_pos (T : Shape) : 0 < E T := by
  cases T with
  | leaf => norm_num [E, DE]
  | fork L R =>
      have hd := D_pos (.fork L R)
      simp only [D, E, DE] at hd ⊢
      omega

theorem conductance_pos (T : Shape) : 0 < conductance T := by
  exact div_pos (by exact_mod_cast D_pos T) (by exact_mod_cast E_pos T)

theorem conductance_fork (L R : Shape) :
    conductance (.fork L R) =
      (conductance L + conductance R) / (1 + conductance L + conductance R) := by
  have hL : (E L : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast E_pos L)
  have hR : (E R : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast E_pos R)
  have hLR : (E (.fork L R) : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast E_pos _)
  have hp : 1 + conductance L + conductance R ≠ 0 :=
    ne_of_gt (by linarith [conductance_pos L, conductance_pos R])
  unfold conductance at hp ⊢
  apply (div_eq_div_iff hLR hp).2
  simp only [D, E, DE, Nat.cast_add, Nat.cast_mul]
  change (((D L : ℝ) * E R + (E L : ℝ) * D R) *
      (1 + (D L : ℝ) / E L + (D R : ℝ) / E R)) =
    (((D L : ℝ) / E L + (D R : ℝ) / E R) *
      ((D L : ℝ) * E R + (E L : ℝ) * D R + (E L : ℝ) * E R))
  field_simp [hL, hR]
  ring

theorem stem_squares (T : Shape) (s : ℝ) (h : Heights T) :
    stemEnergy T s h = conductance T * s ^ 2 + stemResidual T s h := by
  induction T generalizing s with
  | leaf => simp [stemEnergy, conductance, D, E, DE, stemResidual]
  | fork L R hL hR =>
      rcases h with ⟨x, xL, xR⟩
      change (s - x) ^ 2 + stemEnergy L x xL + stemEnergy R x xR =
        conductance (.fork L R) * s ^ 2 +
          ((1 + conductance L + conductance R) * (x - s / (1 + conductance L + conductance R)) ^ 2 +
            stemResidual L x xL + stemResidual R x xR)
      rw [hL x xL, hR x xR, conductance_fork]
      have hp : 1 + conductance L + conductance R ≠ 0 :=
        ne_of_gt (by linarith [conductance_pos L, conductance_pos R])
      field_simp [hp]
      ring

theorem free_squares (L R : Shape) (h : Heights (.fork L R)) :
    freeEnergy (.fork L R) h =
      (conductance L + conductance R) * h.1 ^ 2 +
        stemResidual L h.1 h.2.1 + stemResidual R h.1 h.2.2 := by
  rw [freeEnergy, stem_squares, stem_squares]
  ring

theorem stem_pivot_product (T : Shape) : stemPivotProduct T = (E T : ℝ) := by
  induction T with
  | leaf => norm_num [stemPivotProduct, E, DE]
  | fork L R hL hR =>
      have eL : (E L : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast E_pos L)
      have eR : (E R : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast E_pos R)
      rw [stemPivotProduct, hL, hR]
      unfold conductance
      change (1 + (D L : ℝ) / E L + (D R : ℝ) / E R) * E L * E R =
        ((D L * E R + E L * D R + E L * E R : ℕ) : ℝ)
      push_cast
      field_simp [eL, eR]
      ring

theorem free_pivot_product (T : Shape) : freePivotProduct T = (D T : ℝ) := by
  cases T with
  | leaf => norm_num [freePivotProduct, D, DE]
  | fork L R =>
      have eL : (E L : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast E_pos L)
      have eR : (E R : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast E_pos R)
      rw [freePivotProduct, stem_pivot_product, stem_pivot_product]
      unfold conductance
      change ((D L : ℝ) / E L + (D R : ℝ) / E R) * E L * E R =
        ((D L * E R + E L * D R : ℕ) : ℝ)
      push_cast
      field_simp [eL, eR]


theorem encoded_energy (T : Shape) (h : Heights T) :
    squaredEdges T (encode T (zeroLeaves T) h) = freeEnergy T h := by
  induction T with
  | leaf => rfl
  | fork L R hL hR =>
      rcases h with ⟨x, xL, xR⟩
      simp only [encode, zeroLeaves, squaredEdges, hL, hR]
      change _ = stemEnergy L x xL + stemEnergy R x xR
      have hstem : ∀ T s h,
          stemEnergy T s h = (s - top T (zeroLeaves T) h) ^ 2 + freeEnergy T h := by
        intro T s h
        cases T <;> simp [stemEnergy, freeEnergy, top, zeroLeaves, add_assoc]
      rw [hstem L, hstem R]
      ring

theorem suppressed_energy (L R : Shape) (h : Heights (.fork L R)) :
    squaredUnrooted L R (unroot L R (zeroLeaves (.fork L R)) h) =
      4 * (h.1 - (top L (zeroLeaves L) h.2.1 +
          top R (zeroLeaves R) h.2.2) / 2) ^ 2 +
        freeEnergy L h.2.1 + freeEnergy R h.2.2 := by
  simp only [squaredUnrooted, unroot, zeroLeaves, encoded_energy]
  ring

theorem suppressed_pivot_product (L R : Shape) :
    4 * freePivotProduct L * freePivotProduct R = 4 * (D L : ℝ) * (D R : ℝ) := by
  rw [free_pivot_product, free_pivot_product]

theorem jacobian_pos (L R : Shape) : 0 < jacobian L R := by
  have hL : (0 : ℝ) < D L := by exact_mod_cast D_pos L
  have hR : (0 : ℝ) < D R := by exact_mod_cast D_pos R
  exact mul_pos (by norm_num) (Real.sqrt_pos.2 (mul_pos hL hR))

theorem jacobian_sq (L R : Shape) : jacobian L R ^ 2 = 4 * (D L : ℝ) * (D R : ℝ) := by
  have h : (0 : ℝ) ≤ (D L : ℝ) * (D R : ℝ) := by positivity
  unfold jacobian
  rw [mul_pow, Real.sq_sqrt h]
  ring

theorem cell_jacobian_pos (L R : Shape) (r : Heights (.fork L R))
    (hr : PositiveRates (.fork L R) r) : 0 < cellJacobian L R r := by
  exact mul_pos (jacobian_pos L R) (rate_product_pos _ r hr)

theorem gram_column_scaling {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix κ ι ℝ) (r : ι → ℝ) :
    ((A * Matrix.diagonal r).transpose * (A * Matrix.diagonal r)).det =
      (∏ i, r i) ^ 2 * (A.transpose * A).det := by
  rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
  have heq : Matrix.diagonal r * A.transpose * (A * Matrix.diagonal r) =
      Matrix.diagonal r * (A.transpose * A) * Matrix.diagonal r := by
    simp only [Matrix.mul_assoc]
  rw [heq]
  simp only [Matrix.det_mul, Matrix.det_diagonal]
  ring

end
end UnrootedDensity
