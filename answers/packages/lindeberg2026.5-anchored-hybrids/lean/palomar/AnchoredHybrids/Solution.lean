module

public import AnchoredHybrids.Listed
public import AnchoredHybrids.Reduction
public import AnchoredHybrids.Peer
public import AnchoredHybrids.Certificate
public import AnchoredHybrids.Conflict

set_option autoImplicit false

@[expose] public section

namespace AnchoredHybridsDraft

open Finset Relation

section
variable {I X V : Type*} [Fintype I] [Fintype X] [Fintype V]
  [DecidableEq I] [PartialOrder I] [DecidableLE I] [DecidableEq V]

theorem anchored_constraints_force_signatures
    {I X V : Type*} [Fintype I] [Fintype X] [Fintype V]
  [DecidableEq I] [PartialOrder I] [DecidableLE I] [DecidableEq V]
    (m : X → Finset I) (g : DAG V) (row : I ↪ V) (leaf : LeafLabel I X ↪ V)
    (h : RealizesAnchored m g row leaf) :
    (∀ x, ActualSignature g row (leaf x) = Augmented m x) ∧
    ∀ i, ActualSignature g row (row i) = Principal i := by
  exact Proof.anchored_constraints_force_signatures m g row leaf h

theorem mixed_signature_has_hybrid
    (m : X → Finset I) (g : DAG V) (row : I ↪ V) (leaf : LeafLabel I X ↪ V)
    (h : RealizesAnchored m g row leaf) (s : Finset I) (hs : s ∈ MixedSignatures m) :
    ∃ v, Hybrid g v ∧ ActualSignature g row v = s := by
  exact Proof.mixed_signature_has_hybrid m g row leaf h s hs

theorem anchored_global_lower
    (m : X → Finset I) (g : DAG V) (row : I ↪ V) (leaf : LeafLabel I X ↪ V)
    (h : RealizesAnchored m g row leaf) :
    (MixedSignatures m).card ≤ HybridCount g := by
  exact Proof.anchored_global_lower m g row leaf h

theorem ancestor_forest_optimum
    (m : X → Finset I) (hf : ForestOrder I) (hu : ∀ x, Upward (m x))
    (hne : Nonempty (LeafLabel I X)) :
    ∃ (n : Nat) (g : DAG (Fin n)) (row : I ↪ Fin n) (leaf : LeafLabel I X ↪ Fin n),
      Rooted g ∧ RealizesAnchored m g row leaf ∧ HybridCount g = (MixedSignatures m).card := by
  exact Proof.ancestor_forest_optimum m hf hu hne

theorem antichain_block_lower
    (m : X → Finset I) (ha : AllIncomparable I) (g : DAG V)
    (row : I ↪ V) (leaf : LeafLabel I X ↪ V)
    (h : RealizesAnchored m g row leaf) (hr : Rooted g) :
    BlockBudget m ≤ Level g := by
  exact Proof.antichain_block_lower m ha g row leaf h hr

theorem antichain_simultaneous_optimum
    (m : X → Finset I) (ha : AllIncomparable I) (hne : Nonempty (LeafLabel I X)) :
    ∃ (n : Nat) (g : DAG (Fin n)) (row : I ↪ Fin n) (leaf : LeafLabel I X ↪ Fin n),
      Rooted g ∧ RealizesAnchored m g row leaf ∧
        HybridCount g = (MixedSignatures m).card ∧ Level g = BlockBudget m := by
  exact Proof.antichain_simultaneous_optimum m ha hne

theorem dag_block_lower (m : X → Finset I) (ha : AllIncomparable I) (g : DAG V)
    (row : I ↪ V) (leaf : LeafLabel I X ↪ V)
    (h : RealizesAnchored m g row leaf) : BlockBudget m ≤ Level g := by
  exact Proof.dag_block_lower m ha g row leaf h

theorem completion_lower (A : Prescription I X) (ha : AllIncomparable I)
    (g : DAG V) (leaf : LeafLabel I X ↪ V) (h : Realizes (Demands A) g leaf) :
    ∃ m : X → Finset I, Completes A m ∧
      (MixedSignatures m).card ≤ HybridCount g ∧ BlockBudget m ≤ Level g := by
  exact Proof.completion_lower A ha g leaf h

theorem completion_upper (A : Prescription I X) (ha : AllIncomparable I)
    (m : X → Finset I) (hc : Completes A m) (hne : Nonempty (LeafLabel I X)) :
    ∃ (n : ℕ) (g : DAG (Fin n)) (leaf : LeafLabel I X ↪ Fin n),
      Rooted g ∧ Realizes (Demands A) g leaf ∧
      HybridCount g = (MixedSignatures m).card ∧ Level g = BlockBudget m := by
  exact Proof.completion_upper A ha m hc hne

theorem conflict_criterion (A : Prescription I X) (ha : AllIncomparable I)
    (hne : Nonempty (LeafLabel I X)) (network perBlock : Bool) (k : ℕ) :
    Budget (Demands A) (fun _ _ => False) network perBlock k ↔
      ConflictBound A perBlock k := by
  exact Proof.conflict_criterion A ha hne network perBlock k

theorem completion_iff (A : Prescription I X) (ha : AllIncomparable I)
    (hne : Nonempty (LeafLabel I X)) (globalLimit blockLimit : ℕ) (network : Bool) :
    (∃ (n : ℕ) (g : DAG (Fin n)) (leaf : LeafLabel I X ↪ Fin n),
      (network = true → Rooted g) ∧ Realizes (Demands A) g leaf ∧
        HybridCount g ≤ globalLimit ∧ Level g ≤ blockLimit) ↔
    ∃ m : X → Finset I, Completes A m ∧
      (MixedSignatures m).card ≤ globalLimit ∧ BlockBudget m ≤ blockLimit := by
  exact Proof.completion_iff A ha hne globalLimit blockLimit network

end

section
variable {I X V : Type*} [Fintype I] [DecidableEq I]
  [PartialOrder I] [DecidableLE I] [DecidableEq V]

theorem listed_acyclic (m : X → Finset I) (p : Key I X) :
    ¬ TransGen (Listed m) p p := by
  exact Proof.listed_acyclic m p

theorem listed_iff (m : X → Finset I) (g : DAG V) (leaf : LeafLabel I X ↪ V) :
    Realizes (Listed m) g leaf ↔ ∃ row : I ↪ V, RealizesAnchored m g row leaf := by
  exact Proof.listed_iff m g leaf

end

section
variable {I X : Type*}

theorem partial_acyclic (A : Prescription I X) (p : Key I X) :
    ¬ TransGen (Demands A) p p := by
  exact Proof.partial_acyclic A p

end

section
variable {X : Type*} [Fintype X] [DecidableEq X]

theorem color_cost (E : X → X → Prop) (m : X → Finset (ColorRow X))
    (hc : Completes (colorSpec E) m) :
    (MixedSignatures m).card = (univ.image m).card ∧
    BlockBudget m = (univ.image m).card := by
  exact Proof.color_cost E m hc

theorem color_completion (E : X → X → Prop) (k : ℕ) :
    Colorable E k ↔ ∃ m : X → Finset (ColorRow X), Completes (colorSpec E) m ∧
      (univ.image m).card ≤ k := by
  exact Proof.color_completion E k

end

section
variable {X : Type*} [Fintype X]

theorem color_witness (E : X → X → Prop) (k : ℕ) (f : X → Fin k)
    (hf : ∀ x y, E x y → f x ≠ f y) :
    ∃ (n : ℕ) (g : DAG (Fin n)) (leaf : LeafLabel (ColorRow X) X ↪ Fin n),
      Rooted g ∧ Realizes (Demands (colorSpec E)) g leaf ∧
        HybridCount g = (univ.image f).card ∧ Level g = (univ.image f).card := by
  exact Proof.color_witness E k f hf

theorem coloring_reduction (E : X → X → Prop) (k : ℕ) (network perBlock tuple : Bool) :
    Colorable E k ↔ Budget (Demands (colorSpec E))
      (fun p q => tuple = true ∧ p = rowKey .left ∧ q = rowKey .right)
      network perBlock k := by
  exact Proof.coloring_reduction E k network perBlock tuple

end

section
variable {V : Type*} [DecidableEq V]

theorem level_by_pairs [Fintype V] (g : DAG V) : Level g = pairLevel g := by
  exact Proof.level_by_pairs g

end

section
variable {Y V : Type*} [Fintype Y] [DecidableEq V] [Fintype V]

theorem small_model (R S : Sym2 Y → Sym2 Y → Prop) (g : DAG V)
    (leaf : Y ↪ V) (hg : Paired R S g leaf) :
    ∃ n ≤ certificateLimit (Fintype.card Y),
      ∃ (h : DAG (Fin n)) (l : Y ↪ Fin n), Paired R S h l ∧ (Rooted g → Rooted h) ∧
        Slimmer h g := by
  exact Proof.small_model R S g leaf hg

theorem budget_certificate (R S : Sym2 Y → Sym2 Y → Prop) (network perBlock : Bool) (k : ℕ) :
    Budget R S network perBlock k ↔
      ∃ n ≤ certificateLimit (Fintype.card Y), ∃ (g : DAG (Fin n)) (leaf : Y ↪ Fin n),
        (network = true → Rooted g) ∧ Paired R S g leaf ∧
        (if perBlock then Level g else HybridCount g) ≤ k := by
  exact Proof.budget_certificate R S network perBlock k

end

end AnchoredHybridsDraft
