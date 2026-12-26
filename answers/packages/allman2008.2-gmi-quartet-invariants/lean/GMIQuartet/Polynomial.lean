module
public import GMIQuartet.Invariants

public section

namespace GMIQuartet

open scoped BigOperators Matrix

theorem pivot_offDiagonal {k : ℕ} (hk : 2 ≤ k) (j : Fin k) :
    (pivotPair j).1 ≠ (pivotPair j).2 := by
  intro h
  have he := congrArg Fin.val h
  change j.val = (j.val + 1) % k at he
  have hj := j.isLt
  by_cases hj' : j.val + 1 < k
  · rw [Nat.mod_eq_of_lt hj'] at he; omega
  · have eq : j.val + 1 = k := by omega
    rw [eq, Nat.mod_self] at he
    omega

theorem pivot_visible {k : ℕ} (hk : 2 ≤ k) (j : Fin k) (r : Pair k) :
    visible (r, pivotPair j) ∧ visible (pivotPair j,r) := by
  constructor
  · exact fun h => pivot_offDiagonal hk j h.2.1
  · exact fun h => pivot_offDiagonal hk j h.1

theorem generators_vanish (k : ℕ) [NeZero k] (hk : 2 ≤ k) :
    selectedIdeal k ≤ projectedIdeal k := by
  apply Ideal.span_le.mpr
  intro f hf
  rw [SetLike.mem_coe, mem_projectedIdeal]
  intro A B W C D
  let Q := flattenModel A B W C D
  let q : Matrix (Pair k) (Pair k) (ObservedRing k) := observed MvPolynomial.X
  let e : ObservedRing k →+* ℂ := MvPolynomial.eval (fun i : Visible k => model A B W C D i.val)
  change e f = 0
  have ev (r c : Pair k) (hv : visible (r,c)) : e (q r c) = Q r c := by
    simp [e, q, observed, hv, Q, flattenModel]
  have hp : e.mapMatrix (pivot q) = pivot Q := by
    ext i j
    exact ev (pivotPair i) (pivotPair j) (pivot_visible hk j (pivotPair i)).1
  have left : ∀ j, e.mapMatrix (leftFrame q j) = leftFrame Q j := by
    intro j
    ext a b
    exact ev (a,b) (pivotPair j) (pivot_visible hk j (a,b)).1
  have right : ∀ j, e.mapMatrix (rightFrame q j) = rightFrame Q j := by
    intro j
    ext a b
    exact ev (pivotPair j) (a,b) (pivot_visible hk j (a,b)).2
  rcases hf with ⟨r, c, hv, _, _, rfl⟩ | ⟨j, a, b, _, hj⟩
  · have hd : e (pivot q).det = (pivot Q).det := by
      rw [← hp]
      exact RingHom.map_det _ _
    have ha (i j : Fin k) : e ((pivot q).adjugate i j) = (pivot Q).adjugate i j := by
      have eq := e.map_adjugate (pivot q)
      rw [hp] at eq
      exact congrArg (fun m : Square k ℂ => m i j) eq
    have eq : e (edgeEquation q r c) = edgeEquation Q r c := by
      simp only [edgeEquation, map_sub, map_mul, map_sum, hd, ha, ev r c hv]
      simp only [ev r (pivotPair _) (pivot_visible hk _ r).1,
        ev (pivotPair _) c (pivot_visible hk _ c).2]
    rw [eq]
    change edgeEquation (flattenModel A B W C D) r c = 0
    rw [flattenModel_factorization]
    exact edge_equation_of_factorization _ _ r c
  · have mapComm (M : Fin k → Square k (ObservedRing k)) (N : Fin k → Square k ℂ)
        (hm : ∀ i, e.mapMatrix (M i) = N i) :
        e.mapMatrix (commEquation M j) = commEquation N j := by
      simp only [commEquation, map_sub, map_mul, RingHom.map_adjugate, hm]
    have eq := model_cherry_commutation A B W C D j
    rcases hj with rfl | rfl
    · change (e.mapMatrix (commEquation (leftFrame q) j)) a b = 0
      rw [mapComm _ _ left, eq.1, Matrix.zero_apply]
    · change (e.mapMatrix (commEquation (rightFrame q) j)) a b = 0
      rw [mapComm _ _ right, eq.2, Matrix.zero_apply]

end GMIQuartet
