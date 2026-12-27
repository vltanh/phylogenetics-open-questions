module
public import GMIQuartet.Elimination

public section

namespace GMIQuartet

open scoped BigOperators Matrix

theorem example_factorization (k : ℕ) :
    Matrix.of (exampleFlattening (k := k)) =
      Matrix.of (fun r (i : Fin k) => exampleFlattening r (pivotPair i)) *
        Matrix.of (fun (i : Fin k) c => if c = pivotPair i then (1 : ℂ) else 0) := by
  ext r c
  rw [Matrix.mul_apply, Finset.sum_eq_single c.1]
  all_goals simp only [Matrix.of_apply]
  · by_cases hc : c = pivotPair c.1
    · rw [ite_eq_left hc, mul_one, ← hc]
    · rw [ite_eq_right hc, mul_zero]
      unfold exampleFlattening
      rw [ite_eq_right hc]
  · intro j _ hj
    have hne : c ≠ pivotPair j := fun h => hj (congrArg Prod.fst h).symm
    rw [ite_eq_right hne, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem example_observed_minors_zero (k : ℕ) (f : ObservedRing k)
    (hf : f ∈ observedMinors k) :
    MvPolynomial.eval (fun x : Visible k => exampleFlattening x.val.1 x.val.2) f = 0 := by
  obtain ⟨r, c, hv, rfl⟩ := hf
  let M : Square (k+1) (ObservedRing k) := fun i j => observed MvPolynomial.X (r i) (c j)
  let e : ObservedRing k →+* ℂ :=
    MvPolynomial.eval (fun x : Visible k => exampleFlattening x.val.1 x.val.2)
  change e M.det = 0
  rw [RingHom.map_det]
  have hEval (i j : Fin (k+1)) :
      MvPolynomial.eval (fun x : Visible k => exampleFlattening x.val.1 x.val.2)
        (observed MvPolynomial.X (r i) (c j)) = exampleFlattening (r i) (c j) := by
    simp [observed, hv i j]
  have eq : e.mapMatrix M = (Matrix.of (exampleFlattening (k := k))).submatrix r c := by
    ext i j; exact hEval i j
  rw [eq, example_factorization k,
    Matrix.submatrix_mul _ _ r id c Function.bijective_id]
  have rect (A : Matrix (Fin (k+1)) (Fin k) ℂ) (B : Matrix (Fin k) (Fin (k+1)) ℂ) :
      (A * B).det = 0 := by
    by_contra hn
    have hbound := (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_card_width A)
    rw [Matrix.rank_of_det_ne_zero hn] at hbound
    simp only [Fintype.card_fin] at hbound
    omega
  exact rect _ _

theorem three_state_perturbed_cherry :
    commEquation (leftFrame (exampleFlattening : Matrix (Pair 3) (Pair 3) ℂ)) 2 0 2 ≠ 0 := by
  let S := leftFrame (exampleFlattening : Matrix (Pair 3) (Pair 3) ℂ)
  have s0 : S 0 = !![0,1,0;0,0,1;1,0,0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [S, leftFrame, exampleFlattening, pivotPair]
  have s1 : S 1 = !![0,1,0;0,0,2;3,0,0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [S, leftFrame, exampleFlattening, pivotPair]
  have s2 : S 2 = !![0,1,1;0,0,4;9,0,0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [S, leftFrame, exampleFlattening, pivotPair]
  have adj : (S 0).adjugate = !![0,0,1;1,0,0;0,1,0] := by
    rw [s0]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply]
  change commEquation S 2 0 2 ≠ 0
  simp only [commEquation, Matrix.sub_apply, s1, s2, adj]
  norm_num [Matrix.mul_apply, Fin.sum_univ_three]

theorem three_state_minors_insufficient :
    let x := fun i : Visible 3 => exampleFlattening i.val.1 i.val.2
    (∀ f ∈ observedMinors 3, MvPolynomial.eval x f = 0) ∧
      ∃ f ∈ projectedIdeal 3, MvPolynomial.eval x f ≠ 0 := by
  let q : Matrix (Pair 3) (Pair 3) (ObservedRing 3) := observed MvPolynomial.X
  let p := commEquation (leftFrame q) 2 0 2
  let e : ObservedRing 3 →+* ℂ :=
    MvPolynomial.eval (fun i : Visible 3 => exampleFlattening i.val.1 i.val.2)
  refine ⟨example_observed_minors_zero 3, p, ?_, ?_⟩
  · apply generators_vanish 3 (by decide)
    exact Ideal.subset_span (Or.inr ⟨2, 0, 2, by decide, Or.inl rfl⟩)
  · change e p ≠ 0
    have eq (j : Fin 3) : e.mapMatrix (leftFrame q j) = leftFrame exampleFlattening j := by
      ext a b
      have hv := (pivot_visible (by decide : 2 ≤ 3) j (a,b)).1
      simp [e, q, leftFrame, observed, hv]
    have h : e.mapMatrix (commEquation (leftFrame q) 2) =
        commEquation (leftFrame exampleFlattening) 2 := by
      simp only [commEquation, map_sub, map_mul, RingHom.map_adjugate, eq]
    have entry := congrArg (fun M : Square 3 ℂ => M 0 2) h
    change e p = _ at entry
    rw [entry]
    exact three_state_perturbed_cherry

end GMIQuartet
