import RFEnvelopes.Clusters
namespace RFEnvelopes.Tree
variable {α : Type*} [DecidableEq α]

theorem cluster_subset (t : Tree α) {A : Finset α} (h : A ∈ t.clusters) :
    A ⊆ t.labels := by
  induction t with
  | leaf a =>
      have he : A = {a} := by simpa only [clusters, Finset.mem_singleton] using h
      subst A
      exact Finset.Subset.refl _
  | fork l r il ir =>
      simp only [clusters, Finset.mem_insert, Finset.mem_union] at h
      rcases h with rfl | hl | hr
      · exact Finset.Subset.refl _
      · exact (il hl).trans Finset.subset_union_left
      · exact (ir hr).trans Finset.subset_union_right

private theorem pendant_depth_shift (s : Tree α) (x : α) (hx : x ∉ s.labels)
    (A : Finset α) (hne : A.Nonempty) (hsub : A ⊆ s.labels) :
    (fork (leaf x) s).rootDepth A = 1 + s.rootDepth A := by
  have hn : ¬ A ⊆ {x} := by
    intro he
    obtain ⟨a, ha⟩ := hne
    have hax : a = x := by simpa only [Finset.mem_singleton] using he ha
    subst a
    exact hx (hsub ha)
  simp [rootDepth, labels, hn, hsub]

private theorem pendant_events_embed (s g : Tree α) (x : α)
    (hx : x ∉ s.labels) (hsub : g.labels ⊆ s.labels) :
    oneDup (fork (leaf x) s) g = oneDup s g ∧
    duplicates (fork (leaf x) s) g = duplicates s g := by
  induction g with
  | leaf => simp [oneDup, duplicates]
  | fork l r il ir =>
      have hL : l.labels ⊆ s.labels := Finset.subset_union_left.trans hsub
      have hR : r.labels ⊆ s.labels := Finset.subset_union_right.trans hsub
      have hl := il hL
      have hr := ir hR
      have dl := pendant_depth_shift s x hx l.labels (labels_nonempty l) hL
      have dr := pendant_depth_shift s x hx r.labels (labels_nonempty r) hR
      have dp := pendant_depth_shift s x hx (l.labels ∪ r.labels)
        (labels_nonempty (fork l r)) hsub
      simp only [oneDup, duplicates, dl, dr, dp, Nat.add_left_cancel_iff,
        hl.1, hl.2, hr.1, hr.2, and_self]

/-- A concrete common-subtree split: adjoining the same fresh root pendant taxon
preserves all three original scores and half RF. -/
theorem common_pendant_invariance (g s : Tree ℕ) (h : SameTaxa g s) (x : ℕ)
    (hx : x ∉ s.labels) :
    SameTaxa (fork (leaf x) g) (fork (leaf x) s) ∧
    intermediates (fork (leaf x) s) (fork (leaf x) g) = intermediates s g ∧
    crossings (fork (leaf x) s) (fork (leaf x) g) = crossings s g ∧
    loss (fork (leaf x) s) (fork (leaf x) g) = loss s g ∧
    halfRF (fork (leaf x) g) (fork (leaf x) s) = halfRF g s := by
  have hgx : x ∉ g.labels := by simpa only [h.2.2] using hx
  have sg : (fork (leaf x) s).Good :=
    ⟨trivial, h.2.1, by simpa [labels] using hx⟩
  have gg : (fork (leaf x) g).Good :=
    ⟨trivial, h.1, by simpa [labels] using hgx⟩
  have same : SameTaxa (fork (leaf x) g) (fork (leaf x) s) :=
    ⟨gg, sg, by simp only [labels, h.2.2]⟩
  have M := common_pendant_step g s h x hx
  have ev := pendant_events_embed s g x hx (by rw [h.2.2])
  have droot : (fork (leaf x) s).rootDepth ({x} ∪ g.labels) = 0 := by
    rw [h.2.2]
    exact rootDepth_self _ sg
  have dg : (fork (leaf x) s).rootDepth g.labels = 1 := by
    rw [pendant_depth_shift s x hx _ (labels_nonempty g) (by rw [h.2.2])]
    rw [h.2.2, rootDepth_self s h.2.1]
  have dx : (fork (leaf x) s).rootDepth {x} = 1 := by simp [rootDepth, labels]
  have O : oneDup (fork (leaf x) s) (fork (leaf x) g) = oneDup s g := by
    simp only [oneDup, labels, droot, dg, dx, ev.1]
    norm_num
  have D : duplicates (fork (leaf x) s) (fork (leaf x) g) = duplicates s g := by
    simp only [duplicates, labels, droot, dg, dx, ev.2]
    norm_num
  have L : loss (fork (leaf x) s) (fork (leaf x) g) = loss s g := by
    simp only [loss, M, O]
  have C : crossings (fork (leaf x) s) (fork (leaf x) g) = crossings s g := by
    simp only [crossings, L, D]
  have fresh (t : Tree ℕ) (ht : x ∉ t.labels) :
      ({x} : Finset ℕ) ∉ t.clusters ∧ ({x} ∪ t.labels) ∉ t.clusters := by
    constructor
    · intro hc
      exact ht (cluster_subset t hc (by simp))
    · intro hc
      exact ht (cluster_subset t hc (by simp))
  have fg := fresh g hgx
  have fs := fresh s hx
  have eqdiff : (fork (leaf x) g).clusters \ (fork (leaf x) s).clusters =
      g.clusters \ s.clusters := by
    ext A
    simp only [clusters, labels, Finset.mem_sdiff, Finset.mem_insert,
      Finset.mem_union, Finset.mem_singleton, h.2.2]
    constructor
    · intro hh
      rcases hh.1 with ha | ha | ha
      · exact False.elim (hh.2 (Or.inl ha))
      · exact False.elim (hh.2 (Or.inr (Or.inl ha)))
      · exact ⟨ha, fun hs => hh.2 (Or.inr (Or.inr hs))⟩
    · rintro ⟨hg, hs⟩
      refine ⟨Or.inr (Or.inr hg), ?_⟩
      rintro (ha | ha | ha)
      · have hc : {x} ∪ g.labels ∈ g.clusters := by simpa only [h.2.2, ha] using hg
        exact fg.2 hc
      · exact fg.1 (by simpa only [ha] using hg)
      · exact hs ha
  refine ⟨same, M, C, L, ?_⟩
  simp only [halfRF, eqdiff]

theorem pad_size (k m : ℕ) (t : Tree ℕ) : (pad k m t).size = t.size + m := by
  induction m with
  | zero => simp [pad]
  | succ m ih => simp only [pad, size, ih]; omega

theorem pad_labels (k m : ℕ) (t : Tree ℕ)
    (ht : t.labels = Finset.range (k+2)) :
    (pad k m t).labels = Finset.range (k+2+m) := by
  induction m with
  | zero => simpa only [pad, Nat.add_zero] using ht
  | succ m ih =>
      simp only [pad, labels, ih]
      ext a
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_range]
      omega

/-- Attainment for every feasible total taxon count n=k+2+m. -/
theorem padded_upper_witness (k m : ℕ) :
    SameTaxa (pad k m (markedComb (k+1) k)) (pad k m (comb (k+1))) ∧
    (pad k m (markedComb (k+1) k)).size = k+2+m ∧
    halfRF (pad k m (markedComb (k+1) k)) (pad k m (comb (k+1))) = k ∧
    2 * intermediates (pad k m (comb (k+1))) (pad k m (markedComb (k+1) k)) =
      (k : ℤ)*(k+3) ∧
    2 * crossings (pad k m (comb (k+1))) (pad k m (markedComb (k+1) k)) =
      (k : ℤ)*(k+3) ∧
    2 * loss (pad k m (comb (k+1))) (pad k m (markedComb (k+1) k)) =
      (k : ℤ)*(k+5) := by
  induction m with
  | zero =>
      have h := upper_witness k
      simpa only [pad, marked_size, Nat.add_zero] using
        And.intro h.1 (And.intro (marked_size (k+1) k) h.2)
  | succ m ih =>
      have sl : (pad k m (comb (k+1))).labels = Finset.range (k+2+m) :=
        pad_labels k m _ (comb_labels (k+1))
      have fresh : k+2+m ∉ (pad k m (comb (k+1))).labels := by rw [sl]; simp
      have step := common_pendant_invariance _ _ ih.1 (k+2+m) fresh
      rcases ih with ⟨_, hn, hk, hM, hC, hL⟩
      rcases step with ⟨same, M, C, L, K⟩
      refine ⟨same, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [pad, size, hn]; omega
      · simpa only [pad, K] using hk
      · simpa only [pad, M] using hM
      · simpa only [pad, C] using hC
      · simpa only [pad, L] using hL
end RFEnvelopes.Tree
