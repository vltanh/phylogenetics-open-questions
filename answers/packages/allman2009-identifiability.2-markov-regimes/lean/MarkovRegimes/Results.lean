module

public import MarkovRegimes.Defs

public section

namespace MarkovRegimes

open scoped BigOperators

variable {r d m : ℕ}

/-- Concatenating observations multiplies path kernels at the intervening context. -/
theorem path_append (P : Model r d m) (h : Word d m) (w z : List (Fin d)) :
    path P h (w ++ z) = path P h w * path P (follow h w) z := by
  induction w generalizing h with
  | nil => simp [path, follow]
  | cons y w ih =>
    simp only [List.cons_append, path, Matrix.mul_assoc, follow, List.foldl_cons]
    exact congrArg (fun M => edge P h y * M) (ih (advance h y))

private theorem mass_prefixed (P : Model r d m) (h : Word d m) (w : List (Fin d))
    (j : Fin r) :
    massAt P (List.ofFn h ++ w) j = Matrix.vecMul (P.initial h) (path P h w) j := by
  classical
  unfold massAt
  rw [show (List.ofFn h ++ w).take m = List.ofFn h by simp,
    show (List.ofFn h ++ w).drop m = w by simp]
  rw [Finset.sum_eq_single h]
  · simp [Matrix.vecMul, dotProduct]
  · intro a _ different
    have hne : List.ofFn a ≠ List.ofFn h := fun same => different (List.ofFn_injective same)
    simp [hne]
  · simp

/-- Extending a prefix propagates its joint hidden mass by the suffix kernel. -/
theorem continuation_mass (P : Model r d m) (h : Word d m) (u w : List (Fin d))
    (j : Fin r) :
    massAt P (List.ofFn h ++ u ++ w) j =
      Matrix.vecMul (fun i => massAt P (List.ofFn h ++ u) i) (path P (follow h u) w) j := by
  rw [List.append_assoc, mass_prefixed, path_append, ← Matrix.vecMul_vecMul]
  congr 2
  funext i
  exact (mass_prefixed P h u i).symm

private theorem inverse_edge (P : Model r d m) (h : Word d m) (y : Fin d)
    (a : IsUnit P.transition.det) (b : ∀ i, P.emission h y i ≠ 0) :
    (edge P h y)⁻¹ = Matrix.diagonal (fun i => (P.emission h y i)⁻¹) * P.transition⁻¹ := by
  apply Matrix.inv_eq_left_inv
  rw [edge, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_right _ _ a,
    Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases e : i = j
  · subst j
    simp [b i]
  · simp [Matrix.diagonal_apply_ne _ e, Matrix.one_apply_ne e]

/-- Four transition blocks cancel to the diagonal emission cross ratios. -/
theorem rectangle_diagonal (P : Model r d m) (v : Word d m) (R : Rectangle v)
    (nonsingular : P.transition.det ≠ 0) (positive : ∀ h y i, 0 < P.emission h y i) :
    rectangleProduct P R = Matrix.diagonal (ratio P R) := by
  have a : IsUnit P.transition.det := isUnit_iff_ne_zero.mpr nonsingular
  have cancelPair (h : Word d m) (y z : Fin d) :
      (edge P h y)⁻¹ * edge P h z =
        Matrix.diagonal (fun i => (P.emission h y i)⁻¹ * P.emission h z i) := by
    rw [inverse_edge P h y a (fun i => (positive h y i).ne'), edge, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul_cancel_right _ _ a, Matrix.diagonal_mul_diagonal]
  unfold rectangleProduct
  rw [cancelPair, Matrix.mul_assoc, cancelPair, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  unfold ratio
  field_simp [(positive R.source R.output i).ne',
    (positive R.otherSource R.otherOutput i).ne']

/-- Normalized similarity of separating diagonal matrices is a regime permutation. -/
theorem normalized_diagonal_permutation (S : Square r) (δ δ' : Fin r → ℝ)
    (nonsingular : S.det ≠ 0) (separating : Function.Injective δ)
    (normalized : ∀ i, ∑ j, S i j = 1)
    (intertwine : Matrix.diagonal δ * S = S * Matrix.diagonal δ') :
    ∃ σ : Equiv.Perm (Fin r), (∀ i j, S i j = if i = σ j then 1 else 0) ∧
      ∀ j, δ' j = δ (σ j) := by
  classical
  have value {i j : Fin r} (nonzero : S i j ≠ 0) : δ i = δ' j := by
    have h := congrFun (congrFun intertwine i) j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at h
    apply (mul_right_cancel₀ nonzero)
    simpa [mul_comm] using h
  have column (j : Fin r) : ∃ i, S i j ≠ 0 := by
    by_contra! zero
    have h := congrFun (congrFun
      (Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr nonsingular)) j) j
    simp [Matrix.mul_apply, zero] at h
  let f (j : Fin r) : Fin r := (column j).choose
  have picked (j : Fin r) : S (f j) j ≠ 0 := (column j).choose_spec
  have off (i j : Fin r) (different : i ≠ f j) : S i j = 0 := by
    by_contra nonzero
    exact different (separating ((value nonzero).trans (value (picked j)).symm))
  have onto : Function.Surjective f := by
    intro i
    by_contra! none
    have zero : ∀ j, S i j = 0 := fun j => off i j (Ne.symm (none j))
    simpa [zero] using normalized i
  have one (j : Fin r) : S (f j) j = 1 := by
    rw [← normalized (f j)]
    symm
    apply Finset.sum_eq_single j
    · intro l _ hl
      exact off (f j) l (fun same => hl ((Finite.injective_iff_surjective.mpr onto same).symm))
    · simp
  let σ := Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr onto, onto⟩
  refine ⟨σ, ?_, fun j => (value (picked j)).symm⟩
  intro i j
  change S i j = if i = f j then 1 else 0
  split_ifs with h
  · subst i
    exact one j
  · exact off i j h

/-- No nontrivial column scaling of an invertible stochastic matrix is stochastic. -/
theorem stochastic_column_scale (A : Square r) (b : Fin r → ℝ)
    (nonsingular : A.det ≠ 0)
    (rows : ∀ i, ∑ j, A i j = 1)
    (scaledRows : ∀ i, ∑ j, (A * Matrix.diagonal b) i j = 1) :
    b = 1 := by
  have equal : A.mulVec b = A.mulVec (1 : Fin r → ℝ) := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
    simpa only [Matrix.mul_diagonal, rows i] using scaledRows i
  have h := congrArg (A⁻¹.mulVec) equal
  simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr nonsingular),
    Matrix.one_mulVec] using h

private theorem advance_drop (h : Word d m) (y : Fin d) :
    List.ofFn (advance h y) = (List.ofFn h ++ [y]).drop 1 := by
  apply List.ext_getElem
  · simp
  · intro i il ir
    simp only [List.length_ofFn] at il
    rw [List.getElem_ofFn, List.getElem_drop, List.getElem_append]
    by_cases hi : i + 1 < m
    · simp [advance, hi, Nat.add_comm 1 i]
    · have last : i + 1 = m := by omega
      simp [advance, last, Nat.add_comm 1 i]

private theorem follow_drop (h : Word d m) (s : List (Fin d)) :
    List.ofFn (follow h s) = (List.ofFn h ++ s).drop s.length := by
  induction s using List.reverseRecOn with
  | nil => simp [follow]
  | append_singleton s y ih =>
    have length : s.length ≤ (List.ofFn h ++ s).length := by simp
    rw [show follow h (s ++ [y]) = advance (follow h s) y by simp [follow, List.foldl_append],
      advance_drop _ _, ih, ← List.drop_append_of_le_length length, List.drop_drop]
    simp [List.append_assoc]

/-- Appending the destination's symbols yields that context from every start. -/
theorem context_destination (h destination : Word d m) :
    follow h (List.ofFn destination) = destination := by
  apply List.ofFn_injective
  simpa using follow_drop h (List.ofFn destination)

private theorem initial_context (x : List (Fin d)) (h : m ≤ x.length) :
    ∃ start : Word d m, List.ofFn start ++ x.drop m = x := by
  let start (i : Fin m) := x[i.val]'(i.isLt.trans_le h)
  suffices List.ofFn start = x.take m from ⟨start, this ▸ List.take_append_drop _ _⟩
  apply List.ext_getElem
  · simp [List.length_take, min_eq_left h]
  · intro i hi hj
    simp [start]

private theorem probability_tail (P : Model r d m) (x w : List (Fin d))
    (h : Word d m) (length : m ≤ x.length) (endContext : x.drop (x.length - m) = List.ofFn h) :
    probability P (x ++ w) = ∑ i, massAt P x i * ∑ j, path P h w i j := by
  obtain ⟨start, wordSplit⟩ := initial_context x length
  have equality : follow start (x.drop m) = h := by
    apply List.ofFn_injective
    rwa [follow_drop, wordSplit, List.length_drop]
  have expand (j : Fin r) := continuation_mass P start (x.drop m) w j
  simp only [wordSplit, equality] at expand
  unfold probability
  simp_rw [expand, Matrix.vecMul, dotProduct, Finset.mul_sum]
  exact Finset.sum_comm

/-- The two observable word matrices factor through the ending hidden regime. -/
theorem block_factorizations (P : Model r d m) (h : Word d m) (y : Fin d) (k : ℕ) :
    firstBlock P h k = leftFactor P h k * rightFactor P h k ∧
      extendedBlock P h y k = leftFactor P h k * edge P h y * rightFactor P (advance h y) k := by
  have tail (u : Word d k) (w : List (Fin d)) :=
    probability_tail P (List.ofFn u ++ List.ofFn h) w h
      (by simp) (by simp)
  constructor
  · ext u v
    exact tail u (List.ofFn v)
  · ext u v
    rw [Matrix.mul_assoc]
    simp only [extendedBlock, List.append_assoc (List.ofFn u ++ List.ofFn h),
      tail, List.singleton_append, path, Matrix.mul_apply, leftFactor,
      rightFactor, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_comm

private theorem transition_along_word (A B : Square r) (S : Word d m → Square r)
    (transport : ∀ h y, A * S (advance h y) = S h * B)
    (h : Word d m) (s : List (Fin d)) :
    A ^ s.length * S (follow h s) = S h * B ^ s.length := by
  induction s generalizing h with
  | nil => simp [follow]
  | cons y s ih =>
    simp only [List.length_cons, follow, List.foldl_cons, pow_succ']
    rw [Matrix.mul_assoc, ← follow, ih, ← Matrix.mul_assoc, transport, Matrix.mul_assoc]

/-- A common invertible transition synchronizes all context gauges. -/
theorem synchronize_contexts (A B : Square r) (S : Word d m → Square r)
    (nonsingular : A.det ≠ 0) (transport : ∀ h y, A * S (advance h y) = S h * B)
    (h v : Word d m) : S h = S v := by
  have left := transition_along_word A B S transport h (List.ofFn h)
  have right := transition_along_word A B S transport h (List.ofFn v)
  rw [context_destination h h, List.length_ofFn] at left
  rw [context_destination h v, List.length_ofFn] at right
  have invertiblePower : IsUnit (A ^ m).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr nonsingular)).pow m)
  have equal := congrArg (fun X : Square r => (A^m)⁻¹ * X) (left.trans right.symm)
  simpa only [Matrix.nonsing_inv_mul_cancel_left _ _ invertiblePower] using equal

private theorem product_inverse (A B : Square r) (a : IsUnit A.det) (b : IsUnit B.det) :
    (A * B)⁻¹ = B⁻¹ * A⁻¹ := by
  apply Matrix.inv_eq_left_inv
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_right _ _ a, Matrix.nonsing_inv_mul _ b]

/-- The square minor calculation leaves a conjugated transition block. -/
theorem compressed_edge (X U E V : Square r) (x : X.det ≠ 0) (u : U.det ≠ 0) :
    (X * U)⁻¹ * (X * E * V) = U⁻¹ * E * V := by
  have ux := isUnit_iff_ne_zero.mpr x
  have uu := isUnit_iff_ne_zero.mpr u
  rw [product_inverse X U ux uu, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul_cancel_right _ _ ux]

private theorem conjugated_inverse (L E R : Square r) (l : IsUnit L.det) (e : IsUnit E.det)
    (rUnit : IsUnit R.det) :
    (L⁻¹ * E * R)⁻¹ = R⁻¹ * E⁻¹ * L := by
  apply Matrix.inv_eq_left_inv
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_nonsing_inv_cancel_right _ _ l,
    Matrix.nonsing_inv_mul_cancel_right _ _ e, Matrix.nonsing_inv_mul _ rUnit]

/-- Context bases cancel around the rectangle, leaving similarity at its destination. -/
theorem compressed_rectangle (L L' U V E F G H : Square r)
    (l : L.det ≠ 0) (l' : L'.det ≠ 0) (u : U.det ≠ 0) (v : V.det ≠ 0)
    (e : E.det ≠ 0) (g : G.det ≠ 0) :
    (L⁻¹ * E * U)⁻¹ * (L⁻¹ * F * V) * (L'⁻¹ * G * V)⁻¹ * (L'⁻¹ * H * U) =
      U⁻¹ * (E⁻¹ * F * G⁻¹ * H) * U := by
  have lUnit := isUnit_iff_ne_zero.mpr l
  have l'Unit := isUnit_iff_ne_zero.mpr l'
  have uUnit := isUnit_iff_ne_zero.mpr u
  have vUnit := isUnit_iff_ne_zero.mpr v
  rw [conjugated_inverse L E U lUnit (isUnit_iff_ne_zero.mpr e) uUnit,
    conjugated_inverse L' G V l'Unit (isUnit_iff_ne_zero.mpr g) vUnit]
  simp only [← Matrix.mul_assoc]
  rw [show ∀ X : Square r, X * L * L⁻¹ = X from
      fun X => Matrix.mul_nonsing_inv_cancel_right _ _ lUnit,
    show ∀ X : Square r, X * V * V⁻¹ = X from
      fun X => Matrix.mul_nonsing_inv_cancel_right _ _ vUnit,
    show ∀ X : Square r, X * L' * L'⁻¹ = X from
      fun X => Matrix.mul_nonsing_inv_cancel_right _ _ l'Unit]

end MarkovRegimes
