module

public import PathFibres.Defs

@[expose] public section

namespace PathFibres

open scoped BigOperators

private theorem interior_card {V : Type*} [DecidableEq V] {d : ℕ} (hd : 0 < d)
    (p : Fin (d + 1) ↪ V) : (pathInterior p).card = d - 1 := by
  have hl : Fin.last d ∈ Finset.univ.erase (0 : Fin (d + 1)) := by
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro h
    have hv := congrArg Fin.val h
    simp at hv
    omega
  rw [pathInterior, Finset.card_image_of_injective _ p.injective,
    Finset.card_erase_of_mem hl, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]
  omega

theorem path_core_order {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq V]
    (taxa : Finset V) (len : ι → ℕ) (paths : ∀ i, Fin (len i + 1) ↪ V)
    (hp : ∀ i, 0 < len i)
    (covers : ∀ v, v ∈ taxa ∨ ∃ i, v ∈ pathInterior (paths i)) :
    Fintype.card V ≤ taxa.card + ∑ i, (len i - 1) := by
  have hcover : Finset.univ ⊆ taxa ∪ Finset.univ.biUnion (fun i => pathInterior (paths i)) := by
    intro v _
    rcases covers v with ht | ⟨i, hi⟩
    · exact Finset.mem_union_left _ ht
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hi⟩)
  rw [← Finset.card_univ]
  calc
    _ ≤ (taxa ∪ Finset.univ.biUnion (fun i => pathInterior (paths i))).card :=
      Finset.card_le_card hcover
    _ ≤ taxa.card + (Finset.univ.biUnion (fun i => pathInterior (paths i))).card :=
      Finset.card_union_le _ _
    _ ≤ taxa.card + ∑ i, (len i - 1) := by
      apply Nat.add_le_add_left
      refine Finset.card_biUnion_le.trans ?_
      exact Finset.sum_le_sum fun i _ => le_of_eq (interior_card (hp i) (paths i))

private theorem socket_mem {V : Type*} (G : SimpleGraph V) (U : Set V) (a : V)
    (hcross : ∀ ⦃u v⦄, G.Adj u v → u ∈ U → v ∉ U → u = a)
    {x y : V} (p : G.Walk x y) (hx : x ∉ U) (hy : y ∈ U) : a ∈ p.support := by
  induction p with
  | nil => exact False.elim (hx hy)
  | @cons u v w e q ih =>
    rw [SimpleGraph.Walk.support_cons]
    apply List.mem_cons_of_mem
    by_cases hv : v ∈ U
    · have h := hcross e.symm hv hx
      simpa [h] using q.start_mem_support
    · exact ih hv hy

theorem pendant_path_avoids {V : Type*} (G : SimpleGraph V) (U : Set V) (a : V)
    (hcross : ∀ ⦃u v⦄, G.Adj u v → u ∈ U → v ∉ U → u = a)
    {x y : V} (p : G.Walk x y) (hp : p.IsPath) (hx : x ∈ U) (hy : y ∈ U)
    (v : V) (hv : v ∈ p.support) : v ∈ U := by
  induction p with
  | nil =>
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv
    subst v
    exact hx
  | @cons u w z e q ih =>
    have hq := (SimpleGraph.Walk.cons_isPath_iff e q).mp hp
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact hx
    · by_cases hw : w ∈ U
      · exact ih hq.1 hw hy hv
      · have ha := hcross e hx hw
        exact False.elim (hq.2 (by simpa only [ha] using socket_mem G U a hcross q hw hy))

theorem saturated_subgraph_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (U : Set V) (hn : U.Nonempty) (hg : G.Connected) (hle : H ≤ G)
    (hinside : ∀ ⦃u v⦄, H.Adj u v → u ∈ U → v ∈ U)
    (hdegree : ∀ u ∈ U, H.degree u = G.degree u) :
    U = Set.univ ∧ H = G := by
  have hfull {u v : V} (hu : u ∈ U) (h : G.Adj u v) : H.Adj u v := by
    have hsub : H.neighborFinset u ⊆ G.neighborFinset u := by
      intro w hw
      exact (G.mem_neighborFinset u w).mpr (hle ((H.mem_neighborFinset u w).mp hw))
    have hsame := Finset.eq_of_subset_of_card_le hsub (le_of_eq (hdegree u hu).symm)
    have hv := (G.mem_neighborFinset u v).mpr h
    rw [← hsame] at hv
    exact (H.mem_neighborFinset u v).mp hv
  obtain ⟨a, ha⟩ := hn
  have hu (b : V) : b ∈ U := by
    have hr := (G.reachable_iff_reflTransGen a b).mp (hg.preconnected a b)
    induction hr with
    | refl => exact ha
    | tail _ h ih => exact hinside (hfull ih h) ih
  exact ⟨Set.eq_univ_of_forall hu, le_antisymm hle (fun _ _ h => hfull (hu _) h)⟩

theorem completion_order_bound (n positions core missing r : ℕ)
    (hcore : core ≤ n + positions) (hmissing : missing ≤ positions) (hr : r ≤ 1) :
    core + 5 * missing + 4 * r ≤ n + 6 * positions + 4 := by
  omega

end PathFibres
