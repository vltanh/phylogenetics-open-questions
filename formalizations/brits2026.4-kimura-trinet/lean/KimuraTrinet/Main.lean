import KimuraTrinet.Defs

open scoped BigOperators

namespace KimuraTrinet

private noncomputable def realize : Quadratic →ₐ[ℚ] ℝ :=
  QuadraticAlgebra.lift ⟨Real.sqrt 71, by
    simp [Rat.smul_def, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 71)]⟩

private theorem realize_formula (x : Quadratic) :
    realize x = (x.re : ℝ) + (x.im : ℝ) * Real.sqrt 71 := by
  simp [realize, Rat.smul_def]

private theorem realize_root : realize exactRoot = Real.sqrt 71 := by
  simp [realize_formula, exactRoot]

private theorem sqrt_bounds : (8 : ℝ) ≤ Real.sqrt 71 ∧ Real.sqrt 71 ≤ 9 := by
  have hpos := Real.sqrt_nonneg 71
  have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 71)
  constructor <;> nlinarith

private def lower (x : Quadratic) : ℚ :=
  x.re + x.im * (if 0 ≤ x.im then 8 else 9)

private theorem lower_le_realize (x : Quadratic) : (lower x : ℝ) ≤ realize x := by
  rw [realize_formula]
  unfold lower
  split
  · rename_i hi
    push_cast
    have h := mul_le_mul_of_nonneg_left sqrt_bounds.1 (show (0 : ℝ) ≤ x.im by exact_mod_cast hi)
    linarith
  · rename_i hi
    push_cast
    have h := mul_le_mul_of_nonpos_left sqrt_bounds.2
      (show (x.im : ℝ) ≤ 0 by exact_mod_cast (lt_of_not_ge hi).le)
    linarith

private theorem realize_pos {x : Quadratic} (h : 0 < lower x) : 0 < realize x :=
  (show (0 : ℝ) < lower x by exact_mod_cast h).trans_le (lower_le_realize x)

private theorem realize_vector (edge : Edge) (x : State) :
    realize (edgeVector exactRoot edge x) = edgeVector (Real.sqrt 71) edge x := by
  cases edge <;> cases x <;>
    simp [edgeVector, map_mul, AlgHom.commutes, realize_root, k2p]

private theorem realize_character (x i : State) :
    realize ((character x i : Quadratic)) = (character x i : ℝ) := by
  unfold character
  split <;> simp

private theorem realize_transition (edge : Edge) (i j : State) :
    realize (transition exactRoot edge i j) = transition (Real.sqrt 71) edge i j := by
  simp [transition, map_mul, map_sum, AlgHom.commutes, realize_vector, realize_character]

private theorem realize_theta (x y z : State) :
    realize (thetaFourier exactRoot x y z) = thetaFourier (Real.sqrt 71) x y z := by
  by_cases h : x = xor y z
  · simp [thetaFourier, h, thetaCore, inheritance, AlgHom.commutes, realize_vector]
  · simp [thetaFourier, h]

private theorem realize_star (x y z : State) :
    realize (starFourier exactRoot x y z) = starFourier (Real.sqrt 71) x y z := by
  by_cases h : x = xor y z
  · simp [starFourier, h, realize_vector]
  · simp [starFourier, h]

set_option maxHeartbeats 0 in
theorem exact_fourier_collision :
    ∀ x y z, thetaFourier exactRoot x y z = starFourier exactRoot x y z := by
  decide +kernel

theorem tree_theta_site_patterns_equal (i j k : State) :
    pattern (thetaFourier (Real.sqrt 71)) i j k =
      pattern (starFourier (Real.sqrt 71)) i j k := by
  have h (x y z : State) :
      thetaFourier (Real.sqrt 71) x y z = starFourier (Real.sqrt 71) x y z := by
    rw [← realize_theta, ← realize_star, exact_fourier_collision]
  simp [pattern, h]

set_option maxHeartbeats 0 in
private theorem vector_margin : ∀ e x, x ≠ .A →
    0 < lower (edgeVector exactRoot e x) ∧ 0 < lower (1 - edgeVector exactRoot e x) := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem transition_margin : ∀ e i j, 0 < lower (transition exactRoot e i j) := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem transition_rows : ∀ e i, ∑ j : State, transition exactRoot e i j = 1 := by
  decide +kernel

theorem explicit_edges_strict_k2p (e : Edge) : StrictK2PEdge e := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · cases e <;> simp [edgeVector, k2p]
  · intro x hx
    obtain ⟨hl, hu⟩ := vector_margin e x hx
    have hp := realize_pos hl
    have hq := realize_pos hu
    rw [realize_vector] at hp
    rw [map_sub, map_one, realize_vector] at hq
    exact ⟨hp, by linarith⟩
  · intro i j
    rw [← realize_transition]
    exact realize_pos (transition_margin e i j)
  · intro i
    have h := congrArg realize (transition_rows e i)
    simpa only [map_sum, realize_transition, map_one] using h
  · cases e <;> simp [edgeVector, k2p]

theorem explicit_edges_strict_k3p (e : Edge) : StrictK3PEdge e :=
  (explicit_edges_strict_k2p e).1

theorem suppressed_edge_product (x : State) :
    edgeVector (Real.sqrt 71) Edge.rootPendant x =
      edgeVector (Real.sqrt 71) Edge.k x * edgeVector (Real.sqrt 71) Edge.k x := by
  cases x <;> norm_num [edgeVector, k2p]

theorem both_inheritance_weights_strict :
    (inheritance : ℝ) = 1/2 ∧ 0 < (inheritance : ℝ) ∧ (inheritance : ℝ) < 1 := by
  norm_num [inheritance]

end KimuraTrinet
