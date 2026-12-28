module

public import EdgeMuConsensus.Conditional
public import EdgeMuConsensus.Paths
public import EdgeMuConsensus.TableBound

set_option autoImplicit false

@[expose] public section

namespace EdgeMuConsensus
open EdgeMuConsensusDraft
open Finset
open scoped Classical

theorem invariant_entry_sum {P X : Type*} [Fintype P] [DecidableEq P]
    (leafCounts : P → X → ℕ) (hybrid : P) (x : X) :
    (∑ p, (if p = hybrid then 2 else 1) * leafCounts p x) =
      2 * leafCounts hybrid x + ∑ p ∈ Finset.univ.erase hybrid, leafCounts p x := by
  exact EdgeMuConsensusProof.invariant_entry_sum leafCounts hybrid x

theorem suffix_vector_injective {P X : Type*} [DecidableEq P]
    (counts : P → X → ℕ) (hybrid : X → ℕ)
    (supports : ∀ p, ∃ x, 0 < counts p x)
    (separated : ∀ p q, p ≠ q → ∀ x, 0 < counts p x → counts q x = 0) :
    Function.Injective (suffixVector counts hybrid) := by
  exact EdgeMuConsensusProof.suffix_vector_injective counts hybrid supports separated

theorem integer_multiplicity_increment (m target : ℕ) :
    |((m + 1 : ℕ) : ℚ) - target| - |(m : ℚ) - target| =
      if m < target then -1 else 1 := by
  exact EdgeMuConsensusProof.integer_multiplicity_increment m target

theorem additive_profile_loss {K I : Type*} [Fintype K] [Fintype I] [DecidableEq K]
    (w : I → ℚ) (input : I → K → ℕ) (background : K → ℕ) (selected : Finset K) :
    profileLoss w input (bump background selected) =
      profileLoss w input background + ∑ key ∈ selected, increase w input background key := by
  exact EdgeMuConsensusProof.additive_profile_loss w input background selected

theorem chain_subset_recurrence {P : Type*} [DecidableEq P]
    (cost : Finset P → ℚ) (value : Finset P → ℚ)
    (hOpt : ∀ ports, optimalChain cost ports (value ports))
    (ports : Finset P) (hPorts : ports.Nonempty) :
    (∀ p ∈ ports, value ports ≤ cost ports + value (ports.erase p)) ∧
    ∃ p ∈ ports, value ports = cost ports + value (ports.erase p) := by
  exact EdgeMuConsensusProof.chain_subset_recurrence cost value hOpt ports hPorts

theorem complementary_paths_optimal {P : Type*} [DecidableEq P]
    (cost : Finset P → ℚ) (value : Finset P → ℚ)
    (hOpt : ∀ ports, optimalChain cost ports (value ports))
    (ports bestSide : Finset P) (hSide : bestSide ⊆ ports)
    (hBest : ∀ side ⊆ ports, value bestSide + value (ports \ bestSide) ≤
      value side + value (ports \ side)) :
    ∃ a b : List P,
      realizes bestSide a ∧ realizes (ports \ bestSide) b ∧
      ∀ side ⊆ ports, ∀ left right,
        realizes side left → realizes (ports \ side) right →
          chainCost cost a + chainCost cost b ≤
            chainCost cost left + chainCost cost right := by
  exact EdgeMuConsensusProof.complementary_paths_optimal cost value hOpt ports bestSide hSide hBest

theorem variable_hybrid_loss_not_separable :
    ¬ ∃ outer inner : Fin 2 → ℚ,
      ∀ a b, nestedLoss a b = outer a + inner b := by
  exact EdgeMuConsensusProof.variable_hybrid_loss_not_separable

theorem disjoint_merge {X : Type*} (O : Finset (Vec X)) (u v a b : Vec X)
    (hu : agrees O u a) (hv : agrees O v b) (h : apart u v) :
    agrees O (u + v) (a + b) := by
  exact EdgeMuConsensusProof.disjoint_merge O u v a b hu hv h

theorem double_exit {X : Type*} (O : Finset (Vec X)) (u a : Vec X)
    (hu : agrees O u a) : agrees O (u + u) (a + a) := by
  exact EdgeMuConsensusProof.double_exit O u a hu

theorem tariff_local {X I : Type*} [Fintype I] (O : Finset (Vec X))
    (w : I → ℚ) (input : I → Tag → Vec X → ℕ) : LocalPrice O (tariff O w input) := by
  exact EdgeMuConsensusProof.tariff_local O w input

theorem thin_exact {X : Type*} (O : Finset (Vec X)) (s : Table X) :
    summary O s (thin O s) ∧
    ∀ x ∈ thin O s, ∀ y ∈ thin O s, agrees O x.1 y.1 → x = y := by
  exact EdgeMuConsensusProof.thin_exact O s

theorem plan_replacement {X : Type*} (O : Finset (Vec X)) (p : Tag → Vec X → ℚ)
    (pr : LocalPrice O p) (d : Plan X) (h g : Vec X) (hh : agrees O h g) :
    summary O (evaluate p id d h) (evaluate p (thin O) d g) := by
  exact EdgeMuConsensusProof.plan_replacement O p pr d h g hh

theorem joint_optimum {X I : Type*} [Fintype I] (O : Finset (Vec X))
    (w : I → ℚ) (input : I → Tag → Vec X → ℕ) (d : Plan X)
    (hn : (evaluate (tariff O w input) id d 0).Nonempty) :
    let p := tariff O w input
    ∃ z ∈ evaluate p (thin O) d 0, z ∈ evaluate p id d 0 ∧
      ∀ x ∈ evaluate p id d 0, finalCost p z ≤ finalCost p x := by
  exact EdgeMuConsensusProof.joint_optimum O w input d hn

theorem table_bound {X : Type*} (O : Finset (Vec X)) (s : Table X)
    (S : Set X) (hs : S.Nonempty) (uniform : ∀ x ∈ s, foot x.1 = S)
    (bits : ℕ) (limit : ∀ z ∈ O, ∀ i, z i < 2^bits) :
    (thin O s).card ≤ O.card * bits + 1 := by
  exact EdgeMuConsensusProof.table_bound O s S hs uniform bits limit

theorem multiset_charges {K I : Type*} [Fintype K] [Fintype I] [DecidableEq K]
    (weight : I → ℚ) (input : I → K → ℕ) (cost : K → ℕ) (keys : Finset K) :
    profileLoss weight input (fun k => if k ∈ keys then cost k else 0) =
    profileLoss weight input (fun _ => 0) +
      ∑ k ∈ keys, ∑ i, weight i * (|(cost k : ℚ) - input i k| - input i k) := by
  exact EdgeMuConsensusProof.multiset_charges weight input cost keys

theorem tagged_injective {V X : Type*} (G : PathGraph V X) (x y : V)
    (tag : (G.child x).card = 1 ↔ (G.child y).card = 1)
    (e : G.count x = G.count y) : x = y := by
  exact EdgeMuConsensusProof.tagged_injective G x y tag e

end EdgeMuConsensus
