module

public import CoupledClusters.Reductions

set_option autoImplicit false

@[expose] public section

namespace CoupledClustersChallenge
open CoupledClusters
noncomputable section
open Finset
open scoped Classical

lemma mem_pre {A : Finset Arc} {u v : V} : u ∈ pre A v ↔ (u, v) ∈ A := by
  constructor
  · intro hu
    obtain ⟨e, he, hfirst⟩ := mem_image.mp hu
    have hsecond := (mem_filter.mp he).2
    have eq : e = (u, v) := Prod.ext hfirst hsecond
    exact eq ▸ (mem_filter.mp he).1
  · intro huv
    exact mem_image.mpr ⟨(u, v), mem_filter.mpr ⟨huv, rfl⟩, rfl⟩

lemma pre_subset {A B : Finset Arc} (h : A ⊆ B) (v : V) : pre A v ⊆ pre B v :=
  fun _ hu => mem_pre.mpr (h (mem_pre.mp hu))

lemma root_mem {N : Graph} {X : Finset ℕ} (h : net N X) : N.root ∈ N.vertices := h.2.2.2.1
lemma arc_vertices {N : Graph} {X : Finset ℕ} (h : net N X) {e : Arc} (he : e ∈ N.arcs) :
    e.1 ∈ N.vertices ∧ e.2 ∈ N.vertices := h.1 e he

lemma root_pre_zero {N : Graph} {X : Finset ℕ} (h : net N X) : (pre N.arcs N.root).card = 0 := by
  have d := h.2.2.2.2.2 N.root (root_mem h)
  by_cases hn : X.card = 1
  · simp [hn] at d
    exact card_eq_zero.mpr d.2.1
  · simp [hn] at d
    exact card_eq_zero.mpr d.2.1

lemma nonroot_pre_count {N : Graph} {X : Finset ℕ} (h : net N X)
    {v : V} (hv : v ∈ N.vertices) (hne : v ≠ N.root) :
    (pre N.arcs v).card = 1 ∨ (pre N.arcs v).card = 2 := by
  have d := h.2.2.2.2.2 v hv
  by_cases hn : X.card = 1
  · simp [hn, hne] at d
  · by_cases ht : v ∈ tips X
    · simp [hn, hne, ht] at d
      exact Or.inl d.1
    · simp [hn, hne, ht] at d
      exact d.elim (fun k => Or.inl k.1) (fun k => Or.inr k.1)

lemma arc_sum {N : Graph} (ends : ∀ e ∈ N.arcs, e.1 ∈ N.vertices ∧ e.2 ∈ N.vertices) :
    N.arcs.card = ∑ v ∈ N.vertices, (pre N.arcs v).card := by
  rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := N.vertices)
    (fun _ he => (ends _ he).2)]
  apply sum_congr rfl
  intro v _
  unfold pre
  symm
  apply card_image_of_injOn
  intro a ha b hb eq
  exact Prod.ext eq ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)

lemma graph_incoming {N : Graph} (ends : ∀ e ∈ N.arcs, e.1 ∈ N.vertices ∧ e.2 ∈ N.vertices)
    (rootV : N.root ∈ N.vertices) (hz : (pre N.arcs N.root).card = 0)
    (count : ∀ v ∈ N.vertices, v ≠ N.root →
      (pre N.arcs v).card = 1 ∨ (pre N.arcs v).card = 2) :
    rank N = (N.vertices.filter (fun v => (pre N.arcs v).card = 2)).card := by
  let R := N.vertices.filter (fun v => (pre N.arcs v).card = 2)
  have filter_eq : (N.vertices.erase N.root).filter (fun v => (pre N.arcs v).card = 2) = R := by
    ext v
    simp only [R, mem_filter, mem_erase]
    constructor
    · exact fun h => ⟨h.1.2, h.2⟩
    · rintro ⟨hv, ht⟩
      exact ⟨⟨fun eq => by simp [eq, hz] at ht, hv⟩, ht⟩
  have incoming : N.arcs.card = (N.vertices.erase N.root).card + R.card := by
    rw [arc_sum ends, ← sum_erase_add _ _ rootV, hz, add_zero]
    calc
      _ = ∑ v ∈ N.vertices.erase N.root, (1 + if (pre N.arcs v).card = 2 then 1 else 0) := by
        apply sum_congr rfl
        intro v hv
        rcases count v (mem_erase.mp hv).2 (mem_erase.mp hv).1 with ht | ht
        · simp [ht]
        · simp [ht]
      _ = _ := by simp [sum_add_distrib, filter_eq]
  change (N.arcs.card + 1) - N.vertices.card = R.card
  rw [incoming, card_erase_of_mem rootV]
  have positive := card_pos.mpr ⟨N.root, rootV⟩
  omega

/-- `lem:rank` Arc surplus counts the indegree-two vertices. -/
theorem Proof.rank_eq_indegree_two {N : Graph} {X : Finset ℕ} (h : net N X) :
    rank N = (N.vertices.filter (fun v => (pre N.arcs v).card = 2)).card := by
  exact graph_incoming (fun _ e => arc_vertices h e) (root_mem h) (root_pre_zero h)
    (fun _ hv hne => nonroot_pre_count h hv hne)

/-- `lem:switch` A rank bound caps the number of distinct switchings. -/
theorem Proof.switching_count {N : Graph} {X : Finset ℕ} (h : net N X) :
    (N.arcs.powerset.filter (switching N)).card ≤ 2 ^ rank N := by
  classical
  let R := N.vertices.filter (fun v => (pre N.arcs v).card = 2)
  let S := N.arcs.powerset.filter (switching N)
  let chooseParent (v : R) : V :=
    Classical.choose (card_pos.mp (show 0 < (pre N.arcs v).card by
      have hc := (mem_filter.mp v.property).2
      omega))
  have chooseMem (v : R) : chooseParent v ∈ pre N.arcs v := Classical.choose_spec
    (card_pos.mp (show 0 < (pre N.arcs v).card by
      have hc := (mem_filter.mp v.property).2
      omega))
  let code (A : Finset Arc) (v : R) : Bool := decide (chooseParent v ∈ pre A v)
  have injective : Set.InjOn code (↑S : Set (Finset Arc)) := by
    intro A hA B hB eq
    have swA : switching N A := (mem_filter.mp hA).2
    have swB : switching N B := (mem_filter.mp hB).2
    have pre_eq (v : V) (hv : v ∈ N.vertices) : pre A v = pre B v := by
      have subA := pre_subset swA.1 v
      have subB := pre_subset swB.1 v
      by_cases root : v = N.root
      · have zero : (pre N.arcs v).card = 0 := root ▸ root_pre_zero h
        have empty := card_eq_zero.mp zero
        exact (Finset.subset_empty.mp (empty ▸ subA)).trans
          (Finset.subset_empty.mp (empty ▸ subB)).symm
      · have countA := swA.2 v hv root
        have countB := swB.2 v hv root
        rcases nonroot_pre_count h hv root with one | two
        · exact (eq_of_subset_of_card_le subA (by omega)).trans
            (eq_of_subset_of_card_le subB (by omega)).symm
        · let r : R := ⟨v, mem_filter.mpr ⟨hv, two⟩⟩
          have key := chooseMem r
          have bits : (chooseParent r ∈ pre A v) ↔ (chooseParent r ∈ pre B v) :=
            decide_eq_decide.mp (congrFun eq r)
          by_cases chose : chooseParent r ∈ pre A v
          · have only : pre A v ⊆ {chooseParent r} :=
              fun a ha => mem_singleton.mpr (card_le_one_iff.mp countA.le ha chose)
            have hBoth : pre A v = {chooseParent r} := Subset.antisymm only (singleton_subset_iff.mpr chose)
            have incl : {chooseParent r} ⊆ pre B v := singleton_subset_iff.mpr (bits.mp chose)
            exact hBoth.trans (eq_of_subset_of_card_le incl (by simp [countB]))
          · have noB : chooseParent r ∉ pre B v := fun h => chose (bits.mpr h)
            have cap : ((pre N.arcs v).erase (chooseParent r)).card = 1 := by
              rw [card_erase_of_mem key, two]
            have ea : pre A v = (pre N.arcs v).erase (chooseParent r) :=
              eq_of_subset_of_card_le (fun u hu => mem_erase.mpr
                ⟨fun he => chose (he ▸ hu), subA hu⟩) (by omega)
            have eb : pre B v = (pre N.arcs v).erase (chooseParent r) :=
              eq_of_subset_of_card_le (fun u hu => mem_erase.mpr
                ⟨fun he => noB (he ▸ hu), subB hu⟩) (by omega)
            exact ea.trans eb.symm
    ext e
    rcases e with ⟨u, v⟩
    constructor
    · intro he
      have hp := mem_pre.mp (show u ∈ pre B v from (pre_eq v (arc_vertices h (swA.1 he)).2) ▸ mem_pre.mpr he)
      exact hp
    · intro he
      have hp := mem_pre.mp (show u ∈ pre A v from (pre_eq v (arc_vertices h (swB.1 he)).2).symm ▸ mem_pre.mpr he)
      exact hp
  calc
    S.card ≤ (univ : Finset (R → Bool)).card :=
      card_le_card_of_injOn code (fun _ _ => mem_univ _) injective
    _ = 2 ^ rank N := by
      simp [Proof.rank_eq_indegree_two h, R]

end
end CoupledClustersChallenge
