module

public import BlockCover

set_option autoImplicit false

@[expose] public section

namespace BlockCoverChallenge

open BlockCover BlockCover.Network

theorem factor_at_ports (P : Shape) (hids : P.vertices.Nodup)
    (hp : P.ports ≠ []) (S : List Pair) (hs : MinimalReduction P.graph S)
    (T : Network) (ht : P.graph.Displays T) :
    (∀ Q ∈ P.ports, MinimalReduction Q.graph (Q.internalProjection S)) ∧
    MinimalReduction (P.contract (Shape.representative S)).graph (P.blockProjection S) ∧
    (T.reduce ((P.ports.flatMap fun Q => Q.internalProjection S) ++
      P.blockProjection S)).leaves = (T.reduce S).leaves := by
  exact BlockCover.factor_at_ports P hids hp S hs T ht

theorem exact_survival_short_blocks (P : Shape) (hids : P.vertices.Nodup)
    (hgood : P.Admissible true) : Optimal P.graph true false P.weight := by
  exact BlockCover.exact_survival_short_blocks P hids hgood

theorem incompatible_short_block_family (P : Shape) (hids : P.vertices.Nodup)
    (hgood : P.Admissible false) :
    ∃ F : Finset Network, IncompatibleFamily P.graph F ∧ F.card = P.weight := by
  exact BlockCover.incompatible_short_block_family P hids hgood

theorem exact_orchard_short_blocks (P : Shape) (hids : P.vertices.Nodup)
    (hgood : P.Admissible true) : Optimal P.graph false false P.ordinary := by
  exact BlockCover.exact_orchard_short_blocks P hids hgood

theorem binary_level_one_finite_tcs (N : Network) (hlevel : LevelOne N) :
    (∃ C : Finset (List Pair), Cover N C false true) ↔
      N.reticulations = ∅ ∨ ShortRootGall N := by
  exact BlockCover.binary_level_one_finite_tcs N hlevel

theorem binary_level_one_tcs_obstruction (N : Network) (hlevel : LevelOne N)
    (hretic : N.reticulations ≠ ∅) (hbad : ¬ ShortRootGall N) :
    ∃ T : Network, N.Displays T ∧ (T.leaves.card = 2 ∨ T.leaves.card = 3) ∧
      ∀ S : List Pair, MinimalReduction N S → TreeChildSequence S →
        ¬ReducedFor N T S false := by
  exact BlockCover.binary_level_one_tcs_obstruction N hlevel hretic hbad

theorem binary_level_one_equal_finite_optima (N : Network) (hlevel : LevelOne N)
    (hgood : N.reticulations = ∅ ∨ ShortRootGall N) :
    ∃ k : ℕ, Optimal N false false k ∧ Optimal N false true k := by
  exact BlockCover.binary_level_one_equal_finite_optima N hlevel hgood

theorem factor_on_every_tree (P : Shape) (hids : P.vertices.Nodup)
    (S : List Pair) (hs : MinimalReduction P.graph S)
    (T : Network) (ht : T.Tree) :
    (∀ Q ∈ P.ports, MinimalReduction Q.graph (Q.internalProjection S)) ∧
    MinimalReduction (P.contract (Shape.representative S)).graph (P.blockProjection S) ∧
    (T.reduce ((P.ports.flatMap fun Q => Q.internalProjection S) ++
      P.blockProjection S)).leaves = (T.reduce S).leaves := by
  exact BlockCover.factor_on_every_tree P hids S hs T ht

theorem exact_nested_survival (P : Shape) (hids : P.vertices.Nodup)
    (hgood : P.Nested false) : Optimal P.graph true false P.weight := by
  exact BlockCover.exact_nested_survival P hids hgood

theorem exact_nested_orchard (P : Shape) (hids : P.vertices.Nodup)
    (hgood : P.Nested true) : Optimal P.graph false false P.ordinary := by
  exact BlockCover.exact_nested_orchard P hids hgood

theorem exact_packed_family (P : Shape) (hids : P.vertices.Nodup)
    (hgood : P.Packed) :
    ∃ F : Finset Network, IncompatibleFamily P.graph F ∧ F.card = P.weight := by
  exact BlockCover.exact_packed_family P hids hgood

theorem exact_thick_diamond (P : Shape) (a m : ℕ) (hids : P.vertices.Nodup)
    (h : P.Thick a m) :
    Optimal P.graph true false ((a+1)*m) ∧
    (∃ F, IncompatibleFamily P.graph F ∧ F.card = a*m) ∧
    (∀ F, IncompatibleFamily P.graph F → F.card ≤ a*m) := by
  exact BlockCover.exact_thick_diamond P a m hids h

theorem exact_paired_fork (X Y : Shape) (a m b n r : ℕ)
    (d : (Shape.fork r X Y).vertices.Nodup) (p : X.Thick a m) (q : Y.Thick b n) :
    Optimal (Shape.fork r X Y).graph false false ((a*b+a+b)*m*n) ∧
    Optimal (Shape.fork r X Y).graph true false ((a*b+a+b)*m*n) := by
  exact BlockCover.exact_paired_fork X Y a m b n r d p q

theorem exact_paired_triangle (X Y : Shape) (a m b n r s t : ℕ)
    (d : (Shape.triangle r s t X Y).vertices.Nodup) (p : X.Thick a m) (q : Y.Thick b n) :
    Optimal (Shape.triangle r s t X Y).graph false false ((a*b+a+b)*m*n) ∧
    Optimal (Shape.triangle r s t X Y).graph true false ((a*b+a+b)*m*n+(b+1)*n) := by
  exact BlockCover.exact_paired_triangle X Y a m b n r s t d p q

end BlockCoverChallenge
