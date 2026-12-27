module

public import NetworkNodalBounds.Bounds
public import NetworkNodalBounds.Power

set_option autoImplicit false

@[expose] public section

namespace NetworkNodalBoundsChallenge

open Finset
open scoped Classical

theorem program_valid {n : ℕ} (p : Plan n) : p.net.IsTCTC := by
  sorry

theorem program_complete {n : ℕ} (N : Network n) (h : N.IsTCTC) :
    ∃ (p : Plan n) (e : N.Vertex ≃ p.Port), e N.root = p.net.root ∧
    (∀ i, e (N.label i) = p.tip i) ∧ ∀ u v, N.arc u v = p.net.arc (e u) (e v) := by
  sorry

theorem split_recurrence {n : ℕ} (p : Plan n) (i j : Fin n) :
    p.entryLength i j = p.net.split i j := by
  sorry

theorem exact_diameter (n : ℕ) (hn : 2 ≤ n) :
    IsGreatest {d : ℕ | ∃ N M : Network n, N.IsTCTC ∧ M.IsTCTC ∧ nodal N M = d}
      (diameterFormula n) := by
  sorry

theorem arithmetic_diameter (n : ℕ) (hn : 2 ≤ n) :
    IsGreatest {d : ℕ | ∃ N M : Network n, N.IsTCTC ∧ M.IsTCTC ∧ nodal N M = d}
      (arithmeticDiameter n) := by
  sorry

theorem depth_envelope {n : ℕ} (hn : 2 ≤ n) (N : Network n) (hN : N.IsTCTC) :
    ∃ birthOrder : Fin n ≃ Fin n,
      ∀ j, N.depth (birthOrder j) ≤ depthCapacity n j.val := by
  sorry

theorem network_upper_bound {n : ℕ} (hn : 3 ≤ n) (N M : Network n)
    (hN : N.IsTCTC) (hM : M.IsTCTC) :
    nodal N M ≤ upperValue n := by
  sorry

theorem refined_upper {n : ℕ} (hn : 2 ≤ n) (N M : Network n)
    (hN : N.IsTCTC) (hM : M.IsTCTC) : nodal N M ≤ refinedValue n := by
  sorry

theorem family_network_valid {n : ℕ} (hn : 3 ≤ n) (p : Fin n ≃ Fin n) :
    (familyNetwork p).IsTCTC ∧ (familyNetwork p).IsBinary := by
  sorry

theorem family_split_formula {n : ℕ} (hn : 3 ≤ n) (p : Fin n ≃ Fin n)
    (i j : Fin n) (hij : i ≠ j) :
    (familyNetwork p).split i j = familySplit n (p i).val (p j).val := by
  sorry

theorem reverse_attains {n : ℕ} (hn : 3 ≤ n) (p q : Fin n ≃ Fin n) (h : ReverseOthers p q) :
    nodal (familyNetwork p) (familyNetwork q) = familyValue n := by
  sorry

theorem fixed_leaf_family_diameter (n : ℕ) (hn : 3 ≤ n) :
    IsGreatest {d : ℕ | ∃ p q : Fin n ≃ Fin n,
      FixesFirst p ∧ FixesFirst q ∧ nodal (familyNetwork p) (familyNetwork q) = d}
      (familyValue n) ∧
    ∃ p q : Fin n ≃ Fin n, ReverseOthers p q ∧
      nodal (familyNetwork p) (familyNetwork q) = familyValue n := by
  sorry

theorem binary_witness (n : ℕ) (hn : 3 ≤ n) :
    ∃ N M : Network n, N.IsTCTC ∧ M.IsTCTC ∧ N.IsBinary ∧ M.IsBinary ∧
      nodal N M = familyValue n := by
  sorry

end NetworkNodalBoundsChallenge
