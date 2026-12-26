module

public import TripartitionTopology.Orders

@[expose] public section

open Finset
open scoped Classical

namespace TripartitionTopology

variable {n : ℕ} {N : Network n}

def rootKey (n : ℕ) : Profile n := (univ, univ)

theorem root_profile (hN : N.Valid) : N.profile N.root = rootKey n := by
  apply Prod.ext
  · exact eq_univ_of_forall fun i => (mem_cluster_iff N.root i).mpr (hN.1 (N.label i))
  · exact eq_univ_of_forall fun i => (mem_strict_cluster_iff N.root i).mpr (dominates_root (N.label i))

private theorem sink_reaches_eq {u v : N.Vertex} (hs : ∀ w, N.arc u w = false)
    (h : N.Reaches u v) : u = v := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨tail, rfl⟩ := List.head?_eq_some_iff.mp hp.1
  cases tail with
  | nil => simpa using hp.2.1
  | cons w rest =>
    have h := (List.isChain_cons_cons.mp hp.2.2).1
    simp [hs] at h

theorem label_profile (hN : N.Valid) (i : Fin n) :
    N.profile (N.label i) = ({i}, {i}) := by
  have hs := (hN.2.2.2 (N.label i)).mpr ⟨i, rfl⟩
  apply Prod.ext <;> apply Finset.ext <;> intro j
  · change j ∈ N.cluster (N.label i) ↔ j ∈ ({i} : Finset (Fin n))
    rw [mem_cluster_iff, mem_singleton]
    exact ⟨fun hr => hN.2.2.1 (sink_reaches_eq hs hr).symm, fun h => h ▸ reaches_self (N.label i)⟩
  · change j ∈ N.strictCluster (N.label i) ↔ j ∈ ({i} : Finset (Fin n))
    rw [mem_strict_cluster_iff, mem_singleton]
    exact ⟨fun hd => hN.2.2.1 (sink_reaches_eq hs (dominates_reaches hN hd)).symm,
      fun h => h ▸ dominates_self (N.label i)⟩

noncomputable def labelClass (N : Network n) (i : Fin n) : N.VisibleClass :=
  ⟨N.profile (N.label i), N.label i, ⟨i, (mem_strict_cluster_iff _ _).mpr (dominates_self _)⟩, rfl⟩

theorem indegree_pos_iff (hN : N.Valid) (v : N.Vertex) :
    0 < N.inDegree v ↔ v ≠ N.root := by
  unfold Network.inDegree
  rw [card_pos]
  constructor
  · rintro ⟨u, hu⟩ rfl
    have ha := (mem_filter.mp hu).2
    have hp : N.IsPath u N.root [u, N.root] := ⟨rfl, rfl, by simp [ha]⟩
    obtain ⟨q, hq, hlen, _⟩ := path_join hp (hN.1 u).choose_spec
    have hc := hN.2.1 u q hq
    have hq' : 0 < (hN.1 u).choose.length := by
      cases hl : (hN.1 u).choose with
      | nil =>
        have he := (hN.1 u).choose_spec.1
        simp [hl] at he
      | cons => simp
    simp only [List.length_cons, List.length_nil] at hlen
    omega
  · intro hn
    obtain ⟨p, hp⟩ := hN.1 v
    obtain ⟨pre, rfl⟩ := List.getLast?_eq_some_iff.mp hp.2.1
    cases he : pre.getLast? with
    | none =>
      have he' : pre = [] := by simpa using he
      subst pre
      exact (hn (by simpa using hp.1)).elim
    | some u =>
      have hu := (List.isChain_append.mp hp.2.2).2.2 u (by simp [he]) v (by simp)
      exact ⟨u, mem_filter.mpr ⟨@mem_univ N.Vertex N.verticesFinite u, hu⟩⟩

theorem arc_support_iff (hN : N.Valid) (K : Profile n) :
    K ∈ N.arcSupport ↔ ∃ v, v ≠ N.root ∧ N.profile v = K := by
  change 0 < N.arcWeight K ↔ _
  unfold Network.arcWeight
  constructor
  · intro hp
    by_contra h
    have hz : (∑ v ∈ @univ N.Vertex N.verticesFinite,
        if N.profile v = K then N.inDegree v else 0) = 0 := by
      apply sum_eq_zero
      intro v _
      split_ifs with he
      · refine Nat.eq_zero_of_not_pos fun hd => h ⟨v, (indegree_pos_iff hN v).mp hd, he⟩
      · rfl
    omega
  · rintro ⟨v, hv, rfl⟩
    have hd : N.inDegree v ≤ (∑ w ∈ @univ N.Vertex N.verticesFinite,
        if N.profile w = N.profile v then N.inDegree w else 0) := by
      simpa using (single_le_sum
        (f := fun w => if N.profile w = N.profile v then N.inDegree w else 0)
        (fun _ _ => Nat.zero_le _) (@mem_univ N.Vertex N.verticesFinite v))
    exact ((indegree_pos_iff hN v).mpr hv).trans_le hd

theorem root_flag_iff (hN : N.Valid) :
    N.rootClassHasOtherVertex ↔ rootKey n ∈ N.arcSupport := by
  rw [arc_support_iff hN, ← root_profile hN]
  rfl

theorem visible_key_iff (hn : 0 < n) (hN : N.Valid) (K : Profile n) :
    (∃ v, N.Visible v ∧ N.profile v = K) ↔
      K.2.Nonempty ∧ (K ∈ N.arcSupport ∨ K = rootKey n) := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨hv, ?_⟩
    by_cases h : v = N.root
    · exact Or.inr (h ▸ root_profile hN)
    · exact Or.inl ((arc_support_iff hN _).mpr ⟨v, h, rfl⟩)
  · rintro ⟨hv, hs | e⟩
    · obtain ⟨v, _, h⟩ := (arc_support_iff hN _).mp hs
      exact ⟨v, show (N.profile v).2.Nonempty by rw [h]; exact hv, h⟩
    · refine ⟨N.root, ?_, (root_profile hN).trans e.symm⟩
      exact ⟨⟨0, hn⟩, (mem_strict_cluster_iff _ _).mpr (dominates_root _)⟩

end TripartitionTopology
