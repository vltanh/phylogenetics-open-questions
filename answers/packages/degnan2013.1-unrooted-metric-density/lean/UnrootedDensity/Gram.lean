module

public import UnrootedDensity.Geometry
public import UnrootedDensity.Measure

@[expose] public section

namespace UnrootedDensity
noncomputable section

open Matrix
open scoped Matrix

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def weighted (w x : ι → ℝ) : ℝ := ∑ i, w i * x i ^ 2

theorem block_prod (p : ℝ) (w : ι → ℝ) (v : κ → ℝ) :
    ∏ i, block p w v i = p * (∏ i, w i) * ∏ j, v j := by
  simp [block, Fintype.prod_sum_type, mul_assoc]

def diagJoin (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
  fromBlocks A 0 0 B

def lower (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) (u : ι → ℝ) (v : κ → ℝ) :
    Matrix (Unit ⊕ ι ⊕ κ) (Unit ⊕ ι ⊕ κ) ℝ :=
  fromBlocks 1 0 (of fun i _ => -Sum.elim u v i) (diagJoin A B)

theorem lower_det [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) (u : ι → ℝ) (v : κ → ℝ) :
    (lower A B u v).det = A.det * B.det := by
  simp [lower, diagJoin, det_fromBlocks_zero₁₂]

theorem lower_eval (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (w u : ι → ℝ) (z v : κ → ℝ) (a p s : ℝ) (x : Unit ⊕ ι ⊕ κ → ℝ) :
    weighted (block p w z) (lower A B u v *ᵥ x - s • block a 0 0) =
      p * (x (.inl ()) - s * a) ^ 2 +
      weighted w (A *ᵥ (fun i => x (.inr (.inl i))) - x (.inl ()) • u) +
      weighted z (B *ᵥ (fun i => x (.inr (.inr i))) - x (.inl ()) • v) := by
  simp [weighted, block, Fintype.sum_sum_type, lower, diagJoin,
    fromBlocks_mulVec, mulVec, dotProduct, Function.comp_def, sub_eq_add_neg,
    mul_comm, add_assoc, add_comm]

theorem stem_matrix (T : Shape) :
    ∃ (A : Matrix (Nodes T) (Nodes T) ℝ) (w u : Nodes T → ℝ),
      A.det = 1 ∧ (∏ i, w i) = stemPivotProduct T ∧
      ∀ (s : ℝ) (x : Nodes T → ℝ),
        weighted w (A *ᵥ x - s • u) = stemResidual T s (coordinates T x) := by
  induction T with
  | leaf =>
    refine ⟨1, 0, 0, det_one, ?_, fun s x => ?_⟩
    · change (∏ _i : Empty, (0 : ℝ)) = 1
      simp
    · change (∑ i : Empty, _) = (0 : ℝ)
      simp
  | fork L R hl hr =>
    obtain ⟨A, w, u, da, pw, ew⟩ := hl
    obtain ⟨B, z, v, db, pz, ez⟩ := hr
    let p := 1 + conductance L + conductance R
    refine ⟨lower A B u v, block p w z, block p⁻¹ 0 0, ?_, ?_, fun s x => ?_⟩
    · exact (lower_det A B u v).trans (by rw [da, db, one_mul])
    · exact (block_prod p w z).trans (by rw [pw, pz, stemPivotProduct])
    · refine (lower_eval A B w u z v p⁻¹ p s x).trans ?_
      rw [ew, ez, ← div_eq_mul_inv]
      rfl

theorem free_matrix (T : Shape) :
    ∃ (A : Matrix (Nodes T) (Nodes T) ℝ) (w : Nodes T → ℝ),
      A.det = 1 ∧ (∏ i, w i) = freePivotProduct T ∧
      ∀ x, weighted w (A *ᵥ x) = freeEnergy T (coordinates T x) := by
  cases T with
  | leaf =>
    refine ⟨1, 0, det_one, ?_, fun x => ?_⟩
    · change (∏ _i : Empty, (0 : ℝ)) = 1
      simp
    · change (∑ i : Empty, _) = (0 : ℝ)
      simp
  | fork L R =>
    obtain ⟨A, w, u, da, pw, ew⟩ := stem_matrix L
    obtain ⟨B, z, v, db, pz, ez⟩ := stem_matrix R
    let p := conductance L + conductance R
    refine ⟨lower A B u v, block p w z, ?_, ?_, fun x => ?_⟩
    · exact (lower_det A B u v).trans (by rw [da, db, one_mul])
    · exact (block_prod p w z).trans (by rw [pw, pz, freePivotProduct])
    · have h := lower_eval A B w u z v 0 p 0 x
      rw [zero_smul, sub_zero, zero_mul, sub_zero, ew, ez] at h
      exact h.trans (free_squares L R (coordinates (.fork L R) x)).symm

theorem head_dot (T : Shape) (x : Nodes T → ℝ) :
    headRow T ⬝ᵥ x = top T (zeroLeaves T) (coordinates T x) := by
  cases T with
  | leaf =>
    change (∑ _ : Empty, _) = (0 : ℝ)
    simp
  | fork L R =>
    change (block 1 (0 : Nodes L → ℝ) (0 : Nodes R → ℝ)) ⬝ᵥ
      (show Unit ⊕ Nodes L ⊕ Nodes R → ℝ from x) = x (.inl ())
    simp [block, dotProduct, Fintype.sum_sum_type]

def upper (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) (u : ι → ℝ) (v : κ → ℝ) :
    Matrix (Unit ⊕ ι ⊕ κ) (Unit ⊕ ι ⊕ κ) ℝ :=
  fromBlocks 1 (of fun _ i => -(Sum.elim u v i) / 2) 0 (diagJoin A B)

theorem upper_det [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) (u : ι → ℝ) (v : κ → ℝ) :
    (upper A B u v).det = A.det * B.det := by
  simp [upper, diagJoin, det_fromBlocks_zero₂₁]

theorem upper_eval (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (w u : ι → ℝ) (z v : κ → ℝ) (x : Unit ⊕ ι ⊕ κ → ℝ) :
    weighted (block 4 w z) (upper A B u v *ᵥ x) =
      4 * (x (.inl ()) - (u ⬝ᵥ (fun i => x (.inr (.inl i))) +
          v ⬝ᵥ (fun i => x (.inr (.inr i)))) / 2) ^ 2 +
      weighted w (A *ᵥ (fun i => x (.inr (.inl i)))) +
      weighted z (B *ᵥ (fun i => x (.inr (.inr i)))) := by
  simp [weighted, block, Fintype.sum_sum_type, upper, diagJoin,
    mulVec, dotProduct, div_mul_eq_mul_div, ← Finset.sum_div]
  ring

theorem suppressed_matrix (L R : Shape) :
    ∃ (P : Matrix (Nodes (.fork L R)) (Nodes (.fork L R)) ℝ)
      (w : Nodes (.fork L R) → ℝ), P.det = 1 ∧
      (∏ i, w i) = 4 * (D L : ℝ) * (D R : ℝ) ∧
      ∀ x, weighted w (P *ᵥ x) = squaredUnrooted L R
        (unroot L R (zeroLeaves (.fork L R)) (coordinates (.fork L R) x)) := by
  obtain ⟨A, w, da, pw, ew⟩ := free_matrix L
  obtain ⟨B, z, db, pz, ez⟩ := free_matrix R
  refine ⟨upper A B (headRow L) (headRow R), block 4 w z, ?_, ?_, fun x => ?_⟩
  · exact (upper_det A B _ _).trans (by rw [da, db, one_mul])
  · exact (block_prod 4 w z).trans (by rw [pw, pz, suppressed_pivot_product])
  · have h := upper_eval A B w (headRow L) z (headRow R) x
    rw [ew, ez, head_dot, head_dot] at h
    exact h.trans (suppressed_energy L R (coordinates (.fork L R) x)).symm

theorem symmetric_ext [DecidableEq ι] (A B : Matrix ι ι ℝ)
    (ha : Aᵀ = A) (hb : Bᵀ = B)
    (h : ∀ x : ι → ℝ, x ⬝ᵥ A *ᵥ x = x ⬝ᵥ B *ᵥ x) : A = B := by
  have he (x y : ι → ℝ) : x ⬝ᵥ A *ᵥ y = x ⬝ᵥ B *ᵥ y := by
    have h' := h (x + y)
    have sa := dotProduct_transpose_mulVec A y x
    have sb := dotProduct_transpose_mulVec B y x
    rw [ha] at sa
    rw [hb] at sb
    simp only [mulVec_add, add_dotProduct, dotProduct_add] at h'
    linarith [h x, h y]
  ext i j
  simpa [mulVec, dotProduct_single] using he (Pi.single i 1) (Pi.single j 1)

theorem weighted_congruence [DecidableEq ι] (P : Matrix ι ι ℝ) (w x : ι → ℝ) :
    x ⬝ᵥ (Pᵀ * (diagonal w * P)) *ᵥ x = weighted w (P *ᵥ x) := by
  rw [← mulVec_mulVec, dotProduct_transpose_mulVec, ← mulVec_mulVec]
  simp [dotProduct, weighted, mulVec_diagonal, pow_two, mul_assoc]

theorem suppressed_gram (L R : Shape)
    (G : Matrix (Nodes (.fork L R)) (Nodes (.fork L R)) ℝ)
    (hs : Gᵀ = G)
    (hg : ∀ x, x ⬝ᵥ G *ᵥ x = squaredUnrooted L R
      (unroot L R (zeroLeaves (.fork L R)) (coordinates (.fork L R) x))) :
    G.det = 4 * (D L : ℝ) * (D R : ℝ) := by
  obtain ⟨P, w, hp, hw, he⟩ := suppressed_matrix L R
  have eq : G = Pᵀ * (diagonal w * P) := by
    apply symmetric_ext _ _ hs
    · simp [transpose_mul, Matrix.mul_assoc]
    · intro x
      rw [weighted_congruence, hg, he]
  rw [eq, det_mul, det_mul, det_transpose, det_diagonal, hp, hw, one_mul, mul_one]

theorem edge_gram (L R : Shape) (A : Matrix κ (Nodes (.fork L R)) ℝ)
    (ha : ∀ x, (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = squaredUnrooted L R
      (unroot L R (zeroLeaves (.fork L R)) (coordinates (.fork L R) x))) :
    (Aᵀ * A).det = jacobian L R ^ 2 := by
  rw [jacobian_sq]
  apply suppressed_gram
  · simp [transpose_mul]
  · intro x
    rw [← mulVec_mulVec, dotProduct_transpose_mulVec, ha]

theorem block_dot (a : ℝ) (u : ι → ℝ) (v : κ → ℝ) (x : Unit ⊕ ι ⊕ κ → ℝ) :
    block a u v ⬝ᵥ x =
      a * x (.inl ()) + u ⬝ᵥ (fun i => x (.inr (.inl i))) +
      v ⬝ᵥ (fun i => x (.inr (.inr i))) := by
  simp [block, dotProduct, Fintype.sum_sum_type, add_assoc]

theorem node_sum (L R : Shape) (f : Nodes (.fork L R) → ℝ) :
    (∑ i, f i) = f (.inl ()) + (∑ i, f (.inr (.inl i))) + (∑ j, f (.inr (.inr j))) := by
  have split (g : Unit ⊕ Nodes L ⊕ Nodes R → ℝ) :
      (∑ i, g i) = g (.inl ()) + (∑ i, g (.inr (.inl i))) + (∑ j, g (.inr (.inr j))) := by
    simp [Fintype.sum_sum_type, add_assoc]
  exact split f

theorem rows_energy (T : Shape) (x : Nodes T → ℝ) :
    (∑ i, (edgeRows T i ⬝ᵥ x) ^ 2) = freeEnergy T (coordinates T x) := by
  induction T with
  | leaf =>
    change (∑ i : Empty, _) = (0 : ℝ)
    simp
  | fork L R ihl ihr =>
    let xl : Nodes L → ℝ := fun i => x (.inr (.inl i))
    let xr : Nodes R → ℝ := fun i => x (.inr (.inr i))
    let t := x (.inl ())
    change (∑ i : Bool ⊕ Branches L ⊕ Branches R, (edgeRows (.fork L R) i ⬝ᵥ
        (show Unit ⊕ Nodes L ⊕ Nodes R → ℝ from x)) ^ 2) =
      stemEnergy L t (coordinates L xl) + stemEnergy R t (coordinates R xr)
    have he (S : Shape) (y : Heights S) :
        stemEnergy S t y = (t - top S (zeroLeaves S) y) ^ 2 + freeEnergy S y := by
      cases S <;> simp [stemEnergy, top, zeroLeaves, freeEnergy, add_assoc]
    rw [he L, he R, ← ihl, ← ihr, ← head_dot, ← head_dot]
    simp [edgeRows, Fintype.sum_sum_type, t, xl, xr, Sum.elim, dotProduct, block, node_sum]
    ring_nf

theorem edge_matrix_energy (L R : Shape) (x : Nodes (.fork L R) → ℝ) :
    (edgeMatrix L R *ᵥ x) ⬝ᵥ (edgeMatrix L R *ᵥ x) =
      squaredUnrooted L R (unroot L R (zeroLeaves (.fork L R)) (coordinates (.fork L R) x)) := by
  let xl : Nodes L → ℝ := fun i => x (.inr (.inl i))
  let xr : Nodes R → ℝ := fun i => x (.inr (.inr i))
  rw [suppressed_energy]
  change (∑ i, (edgeMatrix L R i ⬝ᵥ x) * (edgeMatrix L R i ⬝ᵥ x)) =
    4 * (x (.inl ()) - (top L (zeroLeaves L) (coordinates L xl) +
      top R (zeroLeaves R) (coordinates R xr)) / 2) ^ 2 +
      freeEnergy L (coordinates L xl) + freeEnergy R (coordinates R xr)
  rw [← rows_energy, ← rows_energy, ← head_dot, ← head_dot]
  have row (i : Unit ⊕ Branches L ⊕ Branches R) :
      edgeMatrix L R i = Sum.elim (fun _ => block 2 (-headRow L) (-headRow R))
        (Sum.elim (fun j => block 0 (edgeRows L j) 0) (fun j => block 0 0 (edgeRows R j))) i := rfl
  simp [row, Fintype.sum_sum_type, xl, xr, Sum.elim, dotProduct, block, node_sum]
  ring_nf

theorem unrooted_gram_det (L R : Shape) :
    ((edgeMatrix L R)ᵀ * edgeMatrix L R).det = jacobian L R ^ 2 := by
  exact edge_gram L R (edgeMatrix L R) (edge_matrix_energy L R)

theorem flatten_rates (T : Shape) (r : Heights T) :
    (∏ i, flatten T r i) = rateProduct T r := by
  induction T with
  | leaf =>
    change (∏ _i : Empty, (0 : ℝ)) = 1
    simp
  | fork L R il ir =>
    exact (block_prod r.1 (flatten L r.2.1) (flatten R r.2.2)).trans
      (by rw [il, ir, rateProduct])

theorem cell_gram_det (L R : Shape) (r : Heights (.fork L R)) :
    let A := edgeMatrix L R * diagonal (flatten (.fork L R) r)
    (Aᵀ * A).det = cellJacobian L R r ^ 2 := by
  classical
  dsimp only
  rw [gram_column_scaling, flatten_rates, unrooted_gram_det, cellJacobian, mul_pow, mul_comm]

theorem edge_offsets (T : Shape) (d : Edges T) (c : ℝ) :
    ∃ (a : LeafValues T) (z : Heights T), top T a z = c ∧ encode T a z = d := by
  induction T generalizing c with
  | leaf =>
    refine ⟨c, (), rfl, ?_⟩
    cases d
    rfl
  | fork L R il ir =>
    obtain ⟨a, x, hx, ex⟩ := il d.1.2 (c - d.1.1)
    obtain ⟨b, y, hy, ey⟩ := ir d.2.2 (c - d.2.1)
    exact ⟨(a, b), (c, x, y), rfl, by simp [encode, hx, hy, ex, ey]; rfl⟩

open MeasureTheory
open scoped ENNReal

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
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h : Measurable ((U i).indicator (fun y => f i (B i y) / J i (B i y))) :=
      (((hf i).comp (hB i)).div ((hJ i).comp (hB i))).indicator (hU i)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, withDensity_add_left h, ih,
      withDensity_indicator (hU i), area i, chart_density _ _ _ _ _
        (hF i) (hB i) (hf i) (hJ i) (hBF i) (hJ0 i) (hJTop i)]

end
end UnrootedDensity
