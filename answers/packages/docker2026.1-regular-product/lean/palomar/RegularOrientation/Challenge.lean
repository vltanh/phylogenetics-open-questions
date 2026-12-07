import RegularOrientation.Model

namespace RegularOrientation

theorem square_step_commutation {V W : Type*} (G : Arc V) (H : Arc W)
    (D : Arc (V × W)) (simpleG : simpleUndirected G) (simpleH : simpleUndirected H)
    (oriented : orientation (cartesian G H) D)
    (noCycles : acyclic D) (noShortcuts : nontransitive D)
    {x y : V} {h k : W}
    (horizontalStep : D (x, h) (y, h))
    (verticalStep : D (y, h) (y, k)) :
    D (x, h) (x, k) ∧ D (x, k) (y, k) := by
  sorry

theorem source_reaches_vertices {V : Type*} [Finite V] (D : Arc V) (root : V)
    (noCycles : acyclic D) (oneSource : uniqueSource D root) :
    ∀ x, Relation.ReflTransGen D root x := by
  sorry

theorem source_slice_reaches_vertices {V W : Type*} [Finite V] [Finite W]
    (G : Arc V) (H : Arc W) (D : Arc (V × W))
    (rootG : V) (rootH : W)
    (simpleG : simpleUndirected G) (simpleH : simpleUndirected H)
    (oriented : orientation (cartesian G H) D)
    (noCycles : acyclic D) (noShortcuts : nontransitive D)
    (oneSource : uniqueSource D (rootG, rootH)) :
    (∀ h g, Relation.ReflTransGen (horizontal D h) rootG g) ∧
      (∀ g h, Relation.ReflTransGen (vertical D g) rootH h) := by
  sorry

theorem unique_source_orientation_factors {V W : Type*} [Finite V] [Finite W]
    (G : Arc V) (H : Arc W) (D : Arc (V × W))
    (sG : V) (sH : W)
    (simpleG : simpleUndirected G) (simpleH : simpleUndirected H)
    (oriented : orientation (cartesian G H) D)
    (noCycles : acyclic D) (noShortcuts : nontransitive D)
    (oneSource : uniqueSource D (sG, sH)) :
    D = cartesian (horizontal D sH) (vertical D sG) := by
  sorry

theorem product_lifts_nt_st {V W : Type*} (G D : Arc V) (H E : Arc W)
    (sG tG : V) (sH tH : W)
    (simpleG : simpleUndirected G) (simpleH : simpleUndirected H)
    (left : ntSt G D sG tG) (right : ntSt H E sH tH) :
    ntSt (cartesian G H) (cartesian D E) (sG, sH) (tG, tH) := by
  sorry

theorem product_restricts_nt_st {V W : Type*} [Finite V] [Finite W]
    (G : Arc V) (H : Arc W) (D : Arc (V × W))
    (sG tG : V) (sH tH : W)
    (simpleG : simpleUndirected G) (simpleH : simpleUndirected H)
    (product : ntSt (cartesian G H) D (sG, sH) (tG, tH)) :
    ntSt G (horizontal D sH) sG tG ∧ ntSt H (vertical D sG) sH tH ∧
      D = cartesian (horizontal D sH) (vertical D sG) := by
  sorry

theorem product_degree {V W : Type*} [Finite V] [Finite W]
    (G : Arc V) (H : Arc W) (v : V) (w : W)
    (_simpleG : simpleUndirected G) (simpleH : simpleUndirected H) :
    degree (cartesian G H) (v, w) = degree G v + degree H w := by
  sorry

theorem crown_is_regular (r : ℕ) (_atLeastTwo : 2 ≤ r)
    (v : CrownVertex r) : degree crown v = r := by
  sorry

theorem crown_has_certified_orientation (r : ℕ) (atLeastTwo : 2 ≤ r) :
    ntSt (V := CrownVertex r) crown orientedCrown (0, false) (0, true) := by
  sorry

theorem crown_orientation_unique (r : ℕ) (atLeastTwo : 2 ≤ r)
    (D : Arc (CrownVertex r)) (valid : ntSt crown D (0,false) (0,true)) :
    D = orientedCrown := by
  sorry

theorem edge_factor_degree (v : Bool) : degree edgeFactor v = 1 := by
  sorry

theorem edge_factor_orientation : ntSt edgeFactor edgeOrientation false true := by
  sorry

theorem edge_orientation_unique (D : Arc Bool) (valid : ntSt edgeFactor D false true) :
    D = edgeOrientation := by
  sorry

theorem product_transfer_exists {V W : Type*} [Finite V] [Finite W]
    (G : Arc V) (H E : Arc W) (sG tG : V) (sH tH : W)
    (simpleG : simpleUndirected G) (simpleH : simpleUndirected H)
    (knownFactor : ntSt H E sH tH) :
    (∃ D, ntSt G D sG tG) ↔
      (∃ F, ntSt (cartesian G H) F (sG,sH) (tG,tH)) := by
  sorry

theorem product_transfer_free_exists {V W : Type*} [Finite V] [Finite W]
    (G : Arc V) (H E : Arc W) (sH tH : W)
    (simpleG : simpleUndirected G) (simpleH : simpleUndirected H)
    (knownFactor : ntSt H E sH tH) :
    (∃ s t D, ntSt G D s t) ↔ (∃ s t F, ntSt (cartesian G H) F s t) := by
  sorry

end RegularOrientation
