module

public import OverlapHybrid.Switchings
import all OverlapHybrid.Defs
import all OverlapHybrid.Switchings

public noncomputable section
namespace OverlapHybrid
open scoped BigOperators

theorem post_card (A : Finset Arc) (v : V) :
    (post A v).card = (A.filter fun e => e.1 = v).card := by
  apply Finset.card_image_of_injOn
  intro a ha b hb he
  exact Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) he

theorem sum_outdegrees {G : Graph} {X : Finset ℕ} (h : net G X) :
    ∑ v ∈ G.vertices, (post G.arcs v).card = G.arcs.card := by
  classical
  have hu : G.vertices.biUnion (fun v => G.arcs.filter fun e => e.1 = v) = G.arcs := by
    ext e
    constructor
    · intro he
      obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp he
      exact (Finset.mem_filter.mp hv).1
    · intro he
      exact Finset.mem_biUnion.mpr ⟨e.1, (h.1 e he).1, Finset.mem_filter.mpr ⟨he, rfl⟩⟩
  simp_rw [post_card]
  conv_rhs => rw [← hu]
  apply Eq.symm
  apply Finset.card_biUnion
  intro a _ b _ hab
  apply Finset.disjoint_left.mpr
  intro e ha hb
  exact hab ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)

private theorem outdegree_indicator {G : Graph} {X : Finset ℕ} (h : net G X)
    (hn : X.card ≠ 1) {v : V} (hv : v ∈ G.vertices) :
    (post G.arcs v).card + (if v ∈ tips X then 2 else 0) +
      (if v ∈ reticulations G then 1 else 0) = 2 := by
  have hd := h.2.2.2.2.2 v hv
  by_cases hr : v = G.root
  · subst v
    simp only [hn, ite_false, ite_true] at hd
    have hi : (pre G.arcs G.root).card = 0 := congrArg Prod.fst hd.2
    have ho : (post G.arcs G.root).card = 2 := congrArg Prod.snd hd.2
    simp [reticulations, hd.1, hi, ho]
  · simp only [hn, hr, ite_false] at hd
    by_cases ht : v ∈ tips X
    · rw [ite_eq_left ht] at hd
      have hi : (pre G.arcs v).card = 1 := congrArg Prod.fst hd
      have ho : (post G.arcs v).card = 0 := congrArg Prod.snd hd
      simp [reticulations, ht, ho, hi]
    · rw [ite_eq_right ht] at hd
      rcases hd with hd | hd
      · have hi : (pre G.arcs v).card = 1 := congrArg Prod.fst hd
        have ho : (post G.arcs v).card = 2 := congrArg Prod.snd hd
        simp [reticulations, ht, ho, hi]
      · have hi : (pre G.arcs v).card = 2 := congrArg Prod.fst hd
        have ho : (post G.arcs v).card = 1 := congrArg Prod.snd hd
        simp [reticulations, ht, ho, hi, hv]

theorem tips_card (X : Finset ℕ) : (tips X).card = X.card :=
  Finset.card_image_of_injective _ Sum.inl_injective

theorem outdegree_balance {G : Graph} {X : Finset ℕ} (h : net G X) (hn : 2 ≤ X.card) :
    G.arcs.card + 2 * X.card + rank G = 2 * G.vertices.card := by
  classical
  have ht : G.vertices.filter (· ∈ tips X) = tips X := by
    ext v
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun hv => ⟨h.2.1 hv, hv⟩⟩
  have hr : G.vertices.filter (· ∈ reticulations G) = reticulations G := by
    ext v
    simp [reticulations]
  have hs : ∑ v ∈ G.vertices,
      ((post G.arcs v).card + (if v ∈ tips X then 2 else 0) +
        (if v ∈ reticulations G then 1 else 0)) = ∑ _ ∈ G.vertices, (2 : ℕ) :=
    Finset.sum_congr rfl (fun _ hv => outdegree_indicator h (by omega) hv)
  have htwo : (∑ v ∈ G.vertices, if v ∈ tips X then (2 : ℕ) else 0) = 2 * X.card := by
    rw [← Finset.sum_filter, ht]
    simp [tips_card, Nat.mul_comm]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_outdegrees h, htwo,
    Finset.sum_boole, hr, ← rank_eq_reticulations h] at hs
  simpa [Nat.mul_comm] using hs

theorem indegree_balance {G : Graph} {X : Finset ℕ} (h : net G X) :
    G.arcs.card + 1 = G.vertices.card + rank G := by
  classical
  have hroot := h.2.2.2.1
  have hn : G.vertices.card - 1 ≤ G.arcs.card := by
    have hv (v : V) (hm : v ∈ G.vertices.erase G.root) : 1 ≤ (pre G.arcs v).card := by
      have hh := Finset.mem_erase.mp hm
      rcases nonroot_indegree h hh.2 hh.1 with he | he <;> omega
    calc
      _ = (G.vertices.erase G.root).card := (Finset.card_erase_of_mem hroot).symm
      _ = ∑ _ ∈ G.vertices.erase G.root, (1 : ℕ) := by simp
      _ ≤ ∑ v ∈ G.vertices.erase G.root, (pre G.arcs v).card := Finset.sum_le_sum hv
      _ ≤ ∑ v ∈ G.vertices, (pre G.arcs v).card :=
        Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
      _ = _ := sum_indegrees h
  unfold rank
  omega

theorem binary_network_size {G : Graph} {X : Finset ℕ} (h : net G X) (hn : 2 ≤ X.card) :
    G.vertices.card = 2 * X.card + 2 * rank G - 1 ∧
    G.arcs.card = 2 * X.card + 3 * rank G - 2 := by
  have hi := indegree_balance h
  have ho := outdegree_balance h hn
  constructor <;> omega

theorem sparse_edit_counts {A N : Graph} {Y X : Finset ℕ}
    (hA : tree A Y) (hN : net N X) (hY : Y ⊆ X) (hn : 2 ≤ Y.card)
    (hv : A.vertices ⊆ N.vertices)
    (hsubdivisions : (A.arcs \ N.arcs).card ≤ (N.vertices \ A.vertices).card) :
    let a := (X \ Y).card
    let r := rank N
    (N.vertices \ A.vertices).card = 2 * (a + r) ∧
    (A.arcs \ N.arcs).card ≤ 2 * (a + r) ∧
    (N.arcs \ A.arcs).card ≤ 4 * (a + r) + r := by
  dsimp only
  have hs := Finset.card_le_card hY
  have hna := binary_network_size hA.2.1 hn
  have hnn := binary_network_size hN (hn.trans hs)
  rw [hA.2.2] at hna
  have hg := Finset.card_sdiff_of_subset hv
  have hm := Finset.card_sdiff_of_subset hY
  have hArcs := Finset.card_sdiff_add_card_inter A.arcs N.arcs
  have hNArcs := Finset.card_sdiff_add_card_inter N.arcs A.arcs
  rw [Finset.inter_comm N.arcs A.arcs] at hNArcs
  omega

theorem edited_feasible {P : Profile} {T : InputTree} {k r : ℕ} {N : Graph}
    (hr : r ≤ k) (he : Edited P T r N) (hd : ∀ t ∈ P, Displays N t) : Feasible P k :=
  ⟨N, he.1, he.2.1 ▸ hr, hd⟩

end OverlapHybrid
