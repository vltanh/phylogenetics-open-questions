module
public import GMIQuartet.Results

public section

namespace GMIQuartet

open scoped BigOperators Matrix

theorem mem_projectedIdeal {k : ℕ} {f : ObservedRing k} :
    f ∈ projectedIdeal k ↔
      ∀ A B W C D : Square k ℂ, MvPolynomial.eval (fun i : Visible k => model A B W C D i.val) f = 0 := by
  rw [projectedIdeal, vanishingIdeal, Ideal.mem_iInf]
  constructor
  · intro h A B W C D
    exact RingHom.mem_ker.mp (h ⟨_, A, B, W, C, D, rfl⟩)
  · rintro h ⟨_, A, B, W, C, D, rfl⟩
    exact RingHom.mem_ker.mpr (h A B W C D)

theorem parameter_evaluation {k : ℕ} (e : Fin 5 × Pair k → ℂ) (f : ObservedRing k) :
    MvPolynomial.eval e (parameterMap k f) =
      MvPolynomial.eval (fun i : Visible k =>
        model (fun a b => e (0, (a,b))) (fun a b => e (1, (a,b)))
          (fun a b => e (2, (a,b))) (fun a b => e (3, (a,b)))
          (fun a b => e (4, (a,b))) i.val) f := by
  let g := (MvPolynomial.eval e).comp (parameterMap k)
  change g f = _
  apply DFunLike.congr_fun
  apply MvPolynomial.ringHom_ext
  · intro z
    simp [g, parameterMap]
  · intro i
    simp [g, parameterMap, model, parameterSymbol, map_sum]

theorem projectedIdeal_prime (k : ℕ) : (projectedIdeal k).IsPrime := by
  have eq : projectedIdeal k = RingHom.ker (parameterMap k) := by
    ext f
    rw [mem_projectedIdeal, RingHom.mem_ker]
    constructor
    · intro hf
      apply MvPolynomial.funext
      intro v
      rw [parameter_evaluation, map_zero]
      exact hf _ _ _ _ _
    · intro hf A B W C D
      let v : Fin 5 × Pair k → ℂ := fun x => (![A, B, W, C, D] x.1) x.2.1 x.2.2
      have hz : MvPolynomial.eval v (parameterMap k f) = 0 := by rw [hf, map_zero]
      rw [parameter_evaluation] at hz
      exact hz
  rw [eq]
  exact RingHom.ker_isPrime _

theorem completion_of_projection {k : ℕ} (A B W C D : Square k ℂ) (x : Pattern k → ℂ) :
    (∀ i : Visible k, x i.val = model A B W C D i.val) ↔
      ∃ w, x = mixture A B W C D w := by
  classical
  constructor
  · intro h
    let w (i : Fin k) := x ((i,i),(i,i)) - model A B W C D ((i,i),(i,i))
    refine ⟨w, funext fun z => ?_⟩
    by_cases hz : visible z
    · simp [mixture, hz, h ⟨z,hz⟩]
    · obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := z
      have hnot : a = b ∧ c = d ∧ a = c := not_not.mp hz
      obtain ⟨rfl, rfl, rfl⟩ := hnot
      simp [mixture, visible, w]
  · rintro ⟨w, rfl⟩ ⟨z, hz⟩
    simp [mixture, hz]

theorem flattenModel_factorization {k : ℕ} {K : Type*} [CommSemiring K]
    (A B W C D : Square k K) :
    flattenModel A B W C D = pairFactors A B * (W * (pairFactors C D).transpose) := by
  ext r c
  change (∑ i, ∑ j, A r.1 i * B r.2 i * W i j * C c.1 j * D c.2 j) = _
  simp only [Matrix.mul_apply, pairFactors, Matrix.transpose_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem leftFrame_factorization {k : ℕ} {K : Type*} [CommSemiring K]
    (A B W C D : Square k K) (j : Fin k) :
    leftFrame (flattenModel A B W C D) j =
      A * Matrix.diagonal (fun i => ∑ u, W i u * C (pivotPair j).1 u * D (pivotPair j).2 u) *
        B.transpose := by
  ext a b
  change (∑ i, ∑ u, A a i * B b i * W i u * C (pivotPair j).1 u * D (pivotPair j).2 u) = _
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun u _ => by ring

theorem flattened_transpose {k : ℕ} {K : Type*} [CommSemiring K] (A B W C D : Square k K) :
    (flattenModel A B W C D).transpose = flattenModel C D W.transpose A B := by
  rw [flattenModel_factorization, flattenModel_factorization, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

theorem model_cherry_commutation {k : ℕ} {K : Type*} [CommRing K] [NeZero k]
    (A B W C D : Square k K) (j : Fin k) :
    commEquation (leftFrame (flattenModel A B W C D)) j = 0 ∧
    commEquation (rightFrame (flattenModel A B W C D)) j = 0 := by
  have left (A B W C D : Square k K) :
      commEquation (leftFrame (flattenModel A B W C D)) j = 0 := by
    have eq : leftFrame (flattenModel A B W C D) =
        fun j => A * Matrix.diagonal (fun i => ∑ u, W i u * C (pivotPair j).1 u * D (pivotPair j).2 u) *
          B.transpose := funext (leftFrame_factorization A B W C D)
    rw [eq]
    exact cherry_factor_commutation A _ _ j
  refine ⟨left A B W C D, ?_⟩
  change commEquation (leftFrame (flattenModel A B W C D).transpose) j = 0
  rw [flattened_transpose]
  exact left C D W.transpose A B

theorem edge_equation_of_factorization {k : ℕ} {K : Type*} [CommRing K]
    (X : Matrix (Pair k) (Fin k) K) (Y : Matrix (Fin k) (Pair k) K) (r c : Pair k) :
    edgeEquation (X * Y) r c = 0 := by
  let L : Square k K := X.submatrix pivotPair id
  let R : Square k K := Y.submatrix id pivotPair
  have pivot_eq : pivot (X * Y) = L * R :=
    Matrix.submatrix_mul X Y pivotPair id pivotPair Function.bijective_id
  let q := X * Y
  have left : q.submatrix id pivotPair = X * R :=
    Matrix.submatrix_mul X Y id id pivotPair Function.bijective_id
  have right : q.submatrix pivotPair id = L * Y :=
    Matrix.submatrix_mul X Y pivotPair id id Function.bijective_id
  have block :
      ∑ i : Fin k, ∑ j : Fin k, q r (pivotPair i) * (pivot q).adjugate i j * q (pivotPair j) c =
      (q.submatrix id pivotPair * ((pivot q).adjugate * q.submatrix pivotPair id)) r c := by
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Finset.mul_sum, mul_assoc]
  have scalar : R * ((L * R).adjugate * L) = (L * R).det • (1 : Square k K) := by
    rw [Matrix.adjugate_mul_distrib]
    calc
      _ = (R * R.adjugate) * (L.adjugate * L) := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [Matrix.mul_adjugate, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul,
          smul_smul, Matrix.det_mul, mul_comm R.det L.det]
  change (pivot q).det * q r c - _ = 0
  rw [block, left, right, pivot_eq]
  have product :
      (X * R) * ((L * R).adjugate * (L * Y)) =
      (L * R).det • q := by
    calc
      _ = X * (R * ((L * R).adjugate * L)) * Y := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [scalar, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  rw [product, Matrix.smul_apply, smul_eq_mul, sub_self]

end GMIQuartet
