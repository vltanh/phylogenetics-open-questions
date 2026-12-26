import FixedTimeCophylogeny.Semantics

namespace FixedTimeCophylogenyChallenge
open FixedTimeCophylogeny

theorem reachability_is_closure (u v : HostVertex) :
    reaches u v ↔ Relation.ReflTransGen HArc u v := by
  exact FixedTimeCophylogeny.reachability_is_closure u v

theorem host_binary : ∀ v : HostVertex,
    let i := ((Finset.univ : Finset HostEdge).filter (fun e => hTarget e = v)).card
    let o := ((Finset.univ : Finset HostEdge).filter (fun e => hSource e = v)).card
    (v = 0 ∧ i = 0 ∧ o = 1) ∨ (i = 1 ∧ o = 2) ∨
      (i = 2 ∧ o = 1) ∨ (v = 11 ∧ i = 1 ∧ o = 0) := by
  exact FixedTimeCophylogeny.host_binary

theorem host_reticulation_count :
    ((Finset.univ : Finset HostVertex).filter (fun v =>
      ((Finset.univ : Finset HostEdge).filter (fun e => hTarget e = v)).card = 2)).card = 5 := by
  exact FixedTimeCophylogeny.host_reticulation_count

theorem fork_table (k a b : Color) :
    fork (pairEdge k) (colorEdge a) (colorEdge b) ↔
      a ≠ b ∧ k = pairOf a b := by
  exact FixedTimeCophylogeny.fork_table k a b

theorem association_map_bijection {n m : ℕ} (I : Incidence n m) (hm : 2 ≤ m) :
    Nonempty ({c : Fin n → Color // proper I c} ≃
      {A : Assignment n m // feasible I hm A}) := by
  exact FixedTimeCophylogeny.association_map_bijection I hm

theorem parasite_node_count (n m : ℕ) (hm : 2 ≤ m) :
    Fintype.card (ParasiteNode n m) = 2*m+4*n-1 := by
  exact FixedTimeCophylogeny.parasite_node_count n m hm

theorem admissible_time_bound (n m : ℕ) (hm : 2 ≤ m) :
    m+11 ≤ 12 + Fintype.card (ParasiteNode n m) := by
  exact FixedTimeCophylogeny.admissible_time_bound n m hm

theorem parasite_arcs_increase {n m : ℕ} (I : Incidence n m) (hm : 2 ≤ m)
    {u v : ParasiteNode n m} (h : PArc I hm u v) : pTime u < pTime v := by
  exact FixedTimeCophylogeny.parasite_arcs_increase I hm h

theorem root_reaches_every_node {n m : ℕ} (I : Incidence n m) (hm : 2 ≤ m)
    (v : ParasiteNode n m) : PReach I hm (pRoot hm) v := by
  exact FixedTimeCophylogeny.root_reaches_every_node I hm v

theorem feasible_all_arcs_stay {n m : ℕ} {I : Incidence n m} {hm : 2 ≤ m}
    {A : Assignment n m} (hA : feasible I hm A)
    {u v : ParasiteNode n m} (h : PArc I hm u v) :
    stays (position A u) (position A v) := by
  exact FixedTimeCophylogeny.feasible_all_arcs_stay hA h

theorem parents_spec {n m : ℕ} (I : Incidence n m) (hm : 2 ≤ m)
    (x y : ParasiteNode n m) : PArc I hm x y ↔ x ∈ pParents I hm y := by
  exact FixedTimeCophylogeny.parents_spec I hm x y

theorem children_spec {n m : ℕ} (I : Incidence n m) (hm : 2 ≤ m)
    (x y : ParasiteNode n m) : PArc I hm x y ↔ y ∈ pChildren I hm x := by
  exact FixedTimeCophylogeny.children_spec I hm x y

theorem parents_nodup {n m : ℕ} (I : Incidence n m) (hm : 2 ≤ m)
    (v : ParasiteNode n m) : (pParents I hm v).Nodup := by
  exact FixedTimeCophylogeny.parents_nodup I hm v

theorem children_nodup {n m : ℕ} (I : Incidence n m) (hm : 2 ≤ m)
    (v : ParasiteNode n m) : (pChildren I hm v).Nodup := by
  exact FixedTimeCophylogeny.children_nodup I hm v

theorem parasite_binary_degrees {n m : ℕ} (I : Incidence n m) (hm : 2 ≤ m)
    (v : ParasiteNode n m) :
    (v = pRoot hm ∧ (pParents I hm v).length = 0 ∧ (pChildren I hm v).length = 2) ∨
    ((pParents I hm v).length = 1 ∧ (pChildren I hm v).length = 2) ∨
    ((pParents I hm v).length = 2 ∧ (pChildren I hm v).length = 1) ∨
    ((pParents I hm v).length = 1 ∧ (pChildren I hm v).length = 0) := by
  exact FixedTimeCophylogeny.parasite_binary_degrees I hm v

theorem parasite_reticulation_count {n m : ℕ} (I : Incidence n m) (hm : 2 ≤ m) :
    Nat.card {v : ParasiteNode n m //
      Nat.card {u : ParasiteNode n m // PArc I hm u v} = 2} = 3*n := by
  exact FixedTimeCophylogeny.parasite_reticulation_count I hm

theorem event_semantics_specialization {n m : ℕ} (I : Incidence n m) (hm : 2 ≤ m)
    (A : Assignment n m) : generalFeasible I hm A ↔ feasible I hm A := by
  exact FixedTimeCophylogeny.event_semantics_specialization I hm A

theorem source_feasibility_iff_coloring {n m : ℕ} (I : Incidence n m) (hm : 2 ≤ m) :
    (∃ A, generalFeasible I hm A) ↔ ∃ c, proper I c := by
  exact FixedTimeCophylogeny.source_feasibility_iff_coloring I hm

theorem source_association_map_bijection {n m : ℕ} (I : Incidence n m) (hm : 2 ≤ m) :
    Nonempty ({c : Fin n → Color // proper I c} ≃
      {A : Assignment n m // generalFeasible I hm A}) := by
  exact FixedTimeCophylogeny.source_association_map_bijection I hm

end FixedTimeCophylogenyChallenge
