import NetworkNodalBounds.Solution

set_option autoImplicit false

namespace NetworkNodalBoundsChallenge

open Finset
open scoped Classical

example {n : ℕ} (p : Plan n) : p.net.IsTCTC := by
  exact NetworkNodalBoundsChallenge.program_valid p

example {n : ℕ} (N : Network n) (h : N.IsTCTC) :
    ∃ (p : Plan n) (e : N.Vertex ≃ p.Port), e N.root = p.net.root ∧
    (∀ i, e (N.label i) = p.tip i) ∧ ∀ u v, N.arc u v = p.net.arc (e u) (e v) := by
  exact NetworkNodalBoundsChallenge.program_complete N h

example {n : ℕ} (p : Plan n) (i j : Fin n) :
    p.entryLength i j = p.net.split i j := by
  exact NetworkNodalBoundsChallenge.split_recurrence p i j

example (n : ℕ) (hn : 2 ≤ n) :
    IsGreatest {d : ℕ | ∃ N M : Network n, N.IsTCTC ∧ M.IsTCTC ∧ nodal N M = d}
      (diameterFormula n) := by
  exact NetworkNodalBoundsChallenge.exact_diameter n hn

example (n : ℕ) (hn : 2 ≤ n) :
    IsGreatest {d : ℕ | ∃ N M : Network n, N.IsTCTC ∧ M.IsTCTC ∧ nodal N M = d}
      (arithmeticDiameter n) := by
  exact NetworkNodalBoundsChallenge.arithmetic_diameter n hn

example {n : ℕ} (hn : 2 ≤ n) (N : Network n) (hN : N.IsTCTC) :
    ∃ birthOrder : Fin n ≃ Fin n,
      ∀ j, N.depth (birthOrder j) ≤ depthCapacity n j.val := by
  exact NetworkNodalBoundsChallenge.depth_envelope hn N hN

example {n : ℕ} (hn : 3 ≤ n) (N M : Network n)
    (hN : N.IsTCTC) (hM : M.IsTCTC) :
    nodal N M ≤ upperValue n := by
  exact NetworkNodalBoundsChallenge.network_upper_bound hn N M hN hM

example {n : ℕ} (hn : 2 ≤ n) (N M : Network n)
    (hN : N.IsTCTC) (hM : M.IsTCTC) : nodal N M ≤ refinedValue n := by
  exact NetworkNodalBoundsChallenge.refined_upper hn N M hN hM

example {n : ℕ} (hn : 3 ≤ n) (p : Fin n ≃ Fin n) :
    (familyNetwork p).IsTCTC ∧ (familyNetwork p).IsBinary := by
  exact NetworkNodalBoundsChallenge.family_network_valid hn p

example {n : ℕ} (hn : 3 ≤ n) (p : Fin n ≃ Fin n)
    (i j : Fin n) (hij : i ≠ j) :
    (familyNetwork p).split i j = familySplit n (p i).val (p j).val := by
  exact NetworkNodalBoundsChallenge.family_split_formula hn p i j hij

example {n : ℕ} (hn : 3 ≤ n) (p q : Fin n ≃ Fin n) (h : ReverseOthers p q) :
    nodal (familyNetwork p) (familyNetwork q) = familyValue n := by
  exact NetworkNodalBoundsChallenge.reverse_attains hn p q h

example (n : ℕ) (hn : 3 ≤ n) :
    IsGreatest {d : ℕ | ∃ p q : Fin n ≃ Fin n,
      FixesFirst p ∧ FixesFirst q ∧ nodal (familyNetwork p) (familyNetwork q) = d}
      (familyValue n) ∧
    ∃ p q : Fin n ≃ Fin n, ReverseOthers p q ∧
      nodal (familyNetwork p) (familyNetwork q) = familyValue n := by
  exact NetworkNodalBoundsChallenge.fixed_leaf_family_diameter n hn

example (n : ℕ) (hn : 3 ≤ n) :
    ∃ N M : Network n, N.IsTCTC ∧ M.IsTCTC ∧ N.IsBinary ∧ M.IsBinary ∧
      nodal N M = familyValue n := by
  exact NetworkNodalBoundsChallenge.binary_witness n hn

end NetworkNodalBoundsChallenge
