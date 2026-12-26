import KimuraTrinet.Defs

namespace KimuraTrinet

theorem exact_fourier_collision :
    ∀ x y z, thetaFourier exactRoot x y z = starFourier exactRoot x y z := by
  sorry

theorem tree_theta_site_patterns_equal (i j k : State) :
    pattern (thetaFourier (Real.sqrt 71)) i j k =
      pattern (starFourier (Real.sqrt 71)) i j k := by
  sorry

theorem explicit_edges_strict_k2p (e : Edge) : StrictK2PEdge e := by
  sorry

theorem explicit_edges_strict_k3p (e : Edge) : StrictK3PEdge e := by
  sorry

theorem suppressed_edge_product (x : State) :
    edgeVector (Real.sqrt 71) Edge.rootPendant x =
      edgeVector (Real.sqrt 71) Edge.k x * edgeVector (Real.sqrt 71) Edge.k x := by
  sorry

theorem both_inheritance_weights_strict :
    (inheritance : ℝ) = 1/2 ∧ 0 < (inheritance : ℝ) ∧ (inheritance : ℝ) < 1 := by
  sorry

end KimuraTrinet
