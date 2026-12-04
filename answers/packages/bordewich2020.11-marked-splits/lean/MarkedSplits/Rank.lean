module
public import MarkedSplits.Defs

@[expose] public noncomputable section
namespace MarkedSplits

open scoped BigOperators

private theorem predecessor_count (A : Finset Arc) (v : V) :
    (pre A v).card = (A.filter fun e => e.2 = v).card := by
  unfold pre
  apply Finset.card_image_of_injOn
  intro a ha b hb hf
  exact Prod.ext hf ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)

/-- The graph rank is the sum of indegree excesses at its nonroot vertices. -/
theorem rank_indegree_excess (G : Graph) (hr : G.root ∈ G.vertices)
    (htarget : ∀ e ∈ G.arcs, e.2 ∈ G.vertices)
    (hzero : (pre G.arcs G.root).card = 0)
    (hp : ∀ v ∈ G.vertices, v ≠ G.root → 1 ≤ (pre G.arcs v).card) :
    rank G = ∑ v ∈ G.vertices.erase G.root, ((pre G.arcs v).card - 1) := by
  have h := Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := G.arcs) (t := G.vertices) htarget
  simp_rw [← predecessor_count] at h
  rw [← Finset.sum_erase_add _ _ hr, hzero, add_zero] at h
  have hsplit : (∑ v ∈ G.vertices.erase G.root, (pre G.arcs v).card) =
      ∑ v ∈ G.vertices.erase G.root, (((pre G.arcs v).card - 1) + 1) := by
    apply Finset.sum_congr rfl
    intro v hv
    obtain ⟨hneq, hv⟩ := Finset.mem_erase.mp hv
    exact (Nat.sub_add_cancel (hp v hv hneq)).symm
  have h' : G.arcs.card = (∑ v ∈ G.vertices.erase G.root, ((pre G.arcs v).card - 1)) +
      (G.vertices.erase G.root).card := by
    calc
      _ = ∑ v ∈ G.vertices.erase G.root, (((pre G.arcs v).card - 1) + 1) := h.trans hsplit
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
        rfl
  have hc := Finset.card_erase_add_one hr
  unfold rank
  omega

/-- Each multi-parent vertex pays for at least one unit of rank. -/
theorem reticulations_bounded_by_rank (G : Graph) (hr : G.root ∈ G.vertices)
    (htarget : ∀ e ∈ G.arcs, e.2 ∈ G.vertices)
    (hzero : (pre G.arcs G.root).card = 0)
    (hp : ∀ v ∈ G.vertices, v ≠ G.root → 1 ≤ (pre G.arcs v).card) :
    (G.vertices.filter fun v => 2 ≤ (pre G.arcs v).card).card ≤ rank G := by
  classical
  let R := G.vertices.filter fun v => 2 ≤ (pre G.arcs v).card
  have hsub : R ⊆ G.vertices.erase G.root := by
    intro v hv
    obtain ⟨hmem, hpre⟩ := Finset.mem_filter.mp hv
    refine Finset.mem_erase.mpr ⟨?_, hmem⟩
    intro he
    subst v
    omega
  have ht : R.card ≤ ∑ v ∈ R, ((pre G.arcs v).card - 1) := by
    calc
      R.card = ∑ _ ∈ R, (1 : ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun v hv => by
        have := (Finset.mem_filter.mp hv).2
        omega)
  exact ht.trans ((Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)).trans_eq
    (rank_indegree_excess G hr htarget hzero hp).symm)

/-- A nontrivial contracted tree retains O(blocks + markers) edges.
All vertices outside the distinguished set have degree three. -/
theorem contracted_tree_edge_bound (distinguished other edges distinguishedDegree : ℕ)
    (tree : edges + 1 = distinguished + other)
    (degreeSum : 2*edges = distinguishedDegree + 3*other)
    (positiveDegree : distinguished ≤ distinguishedDegree) :
    edges + 3 ≤ 2*distinguished := by
  omega

/-- Enumerating the cuts of the uncontracted edges has the claimed
single-exponential cost as a finite set cardinality. -/
theorem forest_cut_budget (edges : Finset Arc) (distinguished : ℕ)
    (cap : edges.card ≤ 2*distinguished) :
    edges.powerset.card ≤ 2 ^ (2*distinguished) := by
  rw [Finset.card_powerset]
  exact Nat.pow_le_pow_right (by decide) cap

end MarkedSplits
