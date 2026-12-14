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

open Finset

theorem compress_columns {n k r : ℕ} (C : Fin k → Fin n → Fin r) (hr : 0 < r) :
    ∃ J : Finset (Fin k), J.card ≤ limit r n ∧ ∀ s, permits C J s ↔ Allowed C s :=
  BackboneDegree.compress_columns C hr

theorem preserve_topologies {n k r : ℕ} (C : Fin k → Fin n → Fin r) (hr : 0 < r) :
    ∃ J : Finset (Fin k), J.card ≤ limit r n ∧ ∀ o t,
      Topology Fin.val (univ.erase o) t →
        ((∀ j ∈ J, Convex (C j) o t) ↔ ∀ j, Convex (C j) o t) :=
  BackboneDegree.preserve_topologies C hr

theorem remainder_criterion {n k r : ℕ} (C : Fin k → Fin n → Fin r) (s : Finset (Fin n))
    (hn : s.Nonempty) : viable C s ↔ restOK C s :=
  BackboneDegree.remainder_criterion C s hn

theorem proper_recurrence {n k r : ℕ} (C : Fin k → Fin n → Fin r) (s : Finset (Fin n))
    (hs : Allowed C s) (hn : 1 < s.card) :
    viable C s ↔ ∃ u ⊂ s, indexed C u ∧ viable C u ∧ restOK C (s \ u) :=
  BackboneDegree.proper_recurrence C s hs hn

theorem table_root {n k r : ℕ} (C : Fin k → Fin n → Fin r) (o : Fin n) :
    viable C (univ.erase o) ↔
      ∃ t, Topology Fin.val (univ.erase o) t ∧ ∀ j, Convex (C j) o t :=
  BackboneDegree.table_root C o

theorem pair_test {n k r : ℕ} (C : Fin k → Fin n → Fin r) (s u v : Finset (Fin n))
    (hd : Disjoint u v) (he : u ∪ v = s) (hs : Allowed C s) (hu : Allowed C u) :
    Allowed C v ↔ ∀ j, ((crosses (C j) s) ∪ (crosses (C j) u)).card ≤ 1 :=
  BackboneDegree.pair_test C s u v hd he hs hu

theorem residual_vector {n k r : ℕ} (C : Fin k → Fin n → Fin r) (s u v : Finset (Fin n))
    (hd : Disjoint u v) (he : u ∪ v = s) (hs : Allowed C s) (hu : Allowed C u)
    (hn : ¬indexed C v) (j : Fin k) :
    crosses (C j) v = crosses (C j) s ∪ crosses (C j) u :=
  BackboneDegree.residual_vector C s u v hd he hs hu hn j

theorem polynomial_time {r n k j : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n) (hk : j ≤ k)
    (hj : j ≤ limit r n) :
    4^r * n^2 * k + 4^r * n * j^2 ≤ 6 * r^5 * 4^r * n^2 * k :=
  BackboneDegree.polynomial_time hr hn hk hj

theorem uniform_time : ∃ c : ℕ, ∀ r n k j : ℕ, 2 ≤ r → 1 ≤ n → j ≤ k → j ≤ limit r n →
    4^r * n^2 * k + 4^r * n * j^2 ≤ c * r^(r-2) * n^2 * k :=
  BackboneDegree.uniform_time

end BackboneDegreeChallenge
