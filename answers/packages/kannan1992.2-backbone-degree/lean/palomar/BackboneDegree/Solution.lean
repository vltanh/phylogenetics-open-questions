module
public import BackboneDegree.Results

noncomputable section
public section

namespace BackboneDegreeChallenge
open BackboneDegree

theorem binary_edge_criterion {n r : Nat} (o : Fin n) (c : Fin n → Fin r)
    (t : Shape (Fin n)) (ht : Topology Fin.val (Finset.univ.erase o) t) :
    Convex c o t ↔ ∀ a ∈ t.clades, Allowed (k := 1) (fun _ => c) a :=
  BackboneDegree.binary_edge_criterion o c t ht

theorem reject_crossing {n k r : Nat} (hn : 3 ≤ n) (C : Fin k → Fin n → Fin r) (o : Fin n)
    (h : ¬Laminar (backbone C o) ∨ ∃ a ∈ backbone C o, ¬Allowed C a) :
    globalCount C o = 0 :=
  BackboneDegree.reject_crossing hn C o h

theorem factor_refinements {n k r : Nat} (hn : 3 ≤ n) (C : Fin k → Fin n → Fin r) (o : Fin n)
    (hL : Laminar (backbone C o)) (hA : ∀ a ∈ backbone C o, Allowed C a) :
    globalCount C o =
      ∏ a ∈ (backbone C o).filter (fun a => 1 < a.card), localCount C (backbone C o) a :=
  BackboneDegree.factor_refinements hn C o hL hA

theorem assemble_witness {n k r : Nat} (hn : 3 ≤ n) (C : Fin k → Fin n → Fin r) (o : Fin n)
    (hL : Laminar (backbone C o)) (hA : ∀ a ∈ backbone C o, Allowed C a)
    (pieces : Finset (Fin n) → Shape (Finset (Fin n)))
    (hp : ∀ h ∈ backbone C o, 1 < h.card →
      Topology LocalKey (children (backbone C o) h) (pieces h) ∧
      ∀ a ∈ (pieces h).clades, Allowed C (a.biUnion id)) :
    ∃ t, Assembles (backbone C o) pieces (Finset.univ.erase o) t ∧
      Topology Fin.val (Finset.univ.erase o) t ∧ ∀ j, Convex (C j) o t :=
  BackboneDegree.assemble_witness hn C o hL hA pieces hp

theorem fans_detect_cut {α : Type} [DecidableEq α] (side p q : Finset α) (a b : α)
    (ha : a ∈ p) (hb : b ∈ q) :
    Divides side p ∧ Divides side q ↔
      ∃ e ∈ fan a p, ∃ f ∈ fan b q, Divides side e ∧ Divides side f :=
  BackboneDegree.fans_detect_cut side p q a b ha hb

theorem count_forks {α : Type} [DecidableEq α] (key : α → Nat) (s : Finset α)
    (P : Finset α → Prop) (a : α) (ha : a ∈ s) (hn : 1 < s.card)
    (hk : Set.InjOn key (s : Set α)) (hp : P s) :
    countShapes key s P = ∑ u ∈ s.powerset.filter (fun u => a ∈ u ∧ u ≠ s),
      countShapes key u P * countShapes key (s \ u) P :=
  BackboneDegree.count_forks key s P a ha hn hk hp

theorem local_work_bound : ∃ c : Nat, ∀ d : Nat, tableWork d ≤ c * 3 ^ d :=
  BackboneDegree.local_work_bound

theorem degree_alphabet_bound : ∃ c : Nat, ∀ r n k : Nat, 2 ≤ r → 1 ≤ n → 1 ≤ k →
    ∀ ds : List Nat, ds.length ≤ n → (∀ d ∈ ds, d ≤ r) →
      n ^ 2 * k + (ds.map (fun d => 3 ^ d)).sum ≤ c * (r ^ (r - 2)) * n ^ 2 * k :=
  BackboneDegree.degree_alphabet_bound

end BackboneDegreeChallenge
