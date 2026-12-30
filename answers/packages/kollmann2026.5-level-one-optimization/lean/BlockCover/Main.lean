module

public import BlockCover.LayerValues

set_option autoImplicit false

@[expose] public section

namespace BlockCover

/-- `lem:factor` -/
theorem factor_at_ports (P : Shape) (hids : P.vertices.Nodup)
    (hp : P.ports ≠ []) (S : List Pair) (hs : MinimalReduction P.graph S)
    (T : Network) (ht : P.graph.Displays T) :
    (∀ Q ∈ P.ports, MinimalReduction Q.graph (Q.internalProjection S)) ∧
    MinimalReduction (P.contract (Shape.representative S)).graph (P.blockProjection S) ∧
    (T.reduce ((P.ports.flatMap fun Q => Q.internalProjection S) ++
      P.blockProjection S)).leaves = (T.reduce S).leaves := by
  have _ := hp
  exact Shape.project hids hs ht.1

/-- `thm:orchard` -/
theorem exact_survival_short_blocks (P : Shape) (hids : P.vertices.Nodup)
    (hgood : P.Admissible true) : Optimal P.graph true false P.weight := by
  exact ((P.values hids (Shape.fits hgood _)).2 (Shape.fits hgood _)).optimal

/-- `thm:orchard` -/
theorem incompatible_short_block_family (P : Shape) (hids : P.vertices.Nodup)
    (hgood : P.Admissible false) :
    ∃ F : Finset Network, IncompatibleFamily P.graph F ∧ F.card = P.weight := by
  exact ((P.values hids (Shape.fits hgood _)).2 (Shape.fits hgood _)).family (Shape.packs hgood)

/-- `thm:orchard` -/
theorem exact_orchard_short_blocks (P : Shape) (hids : P.vertices.Nodup)
    (hgood : P.Admissible true) : Optimal P.graph false false P.ordinary := by
  exact (P.values hids (Shape.fits hgood _)).1

/-- `thm:tcs` -/
theorem binary_level_one_finite_tcs (N : Network) (hlevel : LevelOne N) :
    (∃ C : Finset (List Pair), Cover N C false true) ↔
      N.reticulations = ∅ ∨ ShortRootGall N := by
  constructor
  · rintro ⟨F,c⟩
    by_contra k
    obtain ⟨T,t,_,f⟩ := bad_miss hlevel k
    obtain ⟨S,m,r⟩ := c.2 _ (t.displays hlevel.1)
    exact f _ (c.1 _ m).1 ((c.1 _ m).2 rfl) r
  intro g
  obtain ⟨_,_,⟨F,c,_⟩,_⟩ := good_optimal hlevel g
  exact ⟨_,c⟩

/-- `thm:tcs` -/
theorem binary_level_one_tcs_obstruction (N : Network) (hlevel : LevelOne N)
    (hretic : N.reticulations ≠ ∅) (hbad : ¬ ShortRootGall N) :
    ∃ T : Network, N.Displays T ∧ (T.leaves.card = 2 ∨ T.leaves.card = 3) ∧
      ∀ S : List Pair, MinimalReduction N S → TreeChildSequence S →
        ¬ReducedFor N T S false := by
  obtain ⟨T,t,n,f⟩ := bad_miss hlevel (not_or.mpr ⟨hretic,hbad⟩)
  exact ⟨_,t.displays hlevel.1,n,f⟩

/-- `thm:tcs` -/
theorem binary_level_one_equal_finite_optima (N : Network) (hlevel : LevelOne N)
    (hgood : N.reticulations = ∅ ∨ ShortRootGall N) :
    ∃ k : ℕ, Optimal N false false k ∧ Optimal N false true k := by
  exact good_optimal hlevel hgood

/-- `lem:factor` -/
theorem factor_on_every_tree (P : Shape) (hids : P.vertices.Nodup)
    (S : List Pair) (hs : MinimalReduction P.graph S)
    (T : Network) (ht : T.Tree) :
    (∀ Q ∈ P.ports, MinimalReduction Q.graph (Q.internalProjection S)) ∧
    MinimalReduction (P.contract (Shape.representative S)).graph (P.blockProjection S) ∧
    (T.reduce ((P.ports.flatMap fun Q => Q.internalProjection S) ++
      P.blockProjection S)).leaves = (T.reduce S).leaves := by
  exact Shape.project hids hs ht

/-- `thm:orchard` -/
theorem exact_nested_survival (P : Shape) (hids : P.vertices.Nodup)
    (hgood : P.Nested false) : Optimal P.graph true false P.weight := by
  exact ((P.values hids (Shape.nested_root hgood)).2 hgood).optimal

/-- `thm:orchard` -/
theorem exact_nested_orchard (P : Shape) (hids : P.vertices.Nodup)
    (hgood : P.Nested true) : Optimal P.graph false false P.ordinary := by
  exact (P.values hids hgood).1

/-- `thm:orchard` -/
theorem exact_packed_family (P : Shape) (hids : P.vertices.Nodup)
    (hgood : P.Packed) :
    ∃ F : Finset Network, IncompatibleFamily P.graph F ∧ F.card = P.weight := by
  exact ((P.values hids (Shape.nested_packed hgood _)).2 (Shape.nested_packed hgood _)).family hgood

/-- `thm:packing` -/
theorem exact_thick_diamond (P : Shape) (a m : ℕ) (hids : P.vertices.Nodup)
    (h : P.Thick a m) :
    Optimal P.graph true false ((a+1)*m) ∧
    (∃ F, IncompatibleFamily P.graph F ∧ F.card = a*m) ∧
    (∀ F, IncompatibleFamily P.graph F → F.card ≤ a*m) := by
  exact ⟨(Shape.thick_exact hids h).optimal,Shape.thick_packing hids h⟩

/-- `thm:paired` -/
theorem exact_paired_fork (X Y : Shape) (a m b n r : ℕ)
    (d : (Shape.fork r X Y).vertices.Nodup) (p : X.Thick a m) (q : Y.Thick b n) :
    Optimal (Shape.fork r X Y).graph false false ((a*b+a+b)*m*n) ∧
    Optimal (Shape.fork r X Y).graph true false ((a*b+a+b)*m*n) := by
  exact Shape.fork_paired d p q

/-- `thm:paired` -/
theorem exact_paired_triangle (X Y : Shape) (a m b n r s t : ℕ)
    (d : (Shape.triangle r s t X Y).vertices.Nodup) (p : X.Thick a m) (q : Y.Thick b n) :
    Optimal (Shape.triangle r s t X Y).graph false false ((a*b+a+b)*m*n) ∧
    Optimal (Shape.triangle r s t X Y).graph true false ((a*b+a+b)*m*n+(b+1)*n) := by
  exact Shape.triangle_paired d p q

end BlockCover
