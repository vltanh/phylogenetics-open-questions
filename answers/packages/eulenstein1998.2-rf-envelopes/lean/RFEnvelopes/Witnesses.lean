import RFEnvelopes.Equality
namespace RFEnvelopes.Tree

theorem comb_labels (n : ℕ) : (comb n).labels = Finset.range (n+1) := by
  induction n with
  | zero => simp [comb, labels]
  | succ n ih =>
      simp [comb, labels, ih, Finset.range_add_one, Finset.union_comm, Finset.insert_comm]

theorem comb_size (n : ℕ) : (comb n).size = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [comb, size, ih]; omega

theorem comb_good (n : ℕ) : (comb n).Good := by
  induction n with
  | zero => trivial
  | succ n ih =>
      simp only [comb, Good, labels]
      refine ⟨trivial, ih, ?_⟩
      rw [comb_labels]
      simp

theorem comb_cat (n : ℕ) : (comb n).Caterpillar := by
  induction n with
  | zero => trivial
  | succ n ih => simp [comb, Caterpillar, internal, ih]

theorem marked_labels (x n : ℕ) :
    (markedComb x n).labels = insert x (Finset.range (n+1)) := by
  induction n with
  | zero => simp [markedComb, labels]
  | succ n ih =>
      simp only [markedComb, labels, ih]
      ext a
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert,
        Finset.mem_range]
      omega

theorem marked_size (x n : ℕ) : (markedComb x n).size = n+2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [markedComb, size, ih]; omega

theorem marked_good (x n : ℕ) (h : n < x) : (markedComb x n).Good := by
  induction n with
  | zero =>
      simp only [markedComb, Good, labels]
      refine ⟨trivial, trivial, ?_⟩
      simp
      omega
  | succ n ih =>
      simp only [markedComb, Good, labels]
      refine ⟨trivial, ih (by omega), ?_⟩
      rw [marked_labels]
      simp
      omega

private theorem top_pair_depth_zero (k : ℕ) (A : Finset ℕ)
    (hx : k+1 ∈ A) (hy : 0 ∈ A) : (comb (k+1)).rootDepth A = 0 := by
  have hL : ¬ A ⊆ {k+1} := by
    intro h
    have := h hy
    simp only [Finset.mem_singleton] at this
    omega
  have hR : ¬ A ⊆ (comb k).labels := by
    intro h
    have := h hx
    rw [comb_labels] at this
    simp at this
  simp [comb, rootDepth, labels, hL, hR]

theorem marked_spanning (k n : ℕ) :
    RootSpanning (comb (k+1)) (markedComb (k+1) n) := by
  induction n with
  | zero =>
      simp only [markedComb, RootSpanning, labels]
      refine ⟨top_pair_depth_zero k _ (by simp) (by simp), trivial, trivial⟩
  | succ n ih =>
      simp only [markedComb, RootSpanning, labels]
      refine ⟨?_, trivial, ih⟩
      apply top_pair_depth_zero
      · simp [marked_labels]
      · simp [marked_labels]

/-- Concrete extremizer on k+2 taxa; no numeric score premise is required. -/
def upperComponent (k : ℕ) : Component ℕ where
  gene := markedComb (k+1) k
  species := comb (k+1)
  same := by
    refine ⟨marked_good (k+1) k (by omega), comb_good (k+1), ?_⟩
    simp [marked_labels, comb_labels, Finset.range_add_one]
  nontrivial := by rw [marked_size]; omega

theorem upper_spanning (k : ℕ) :
    (upperComponent k).species.Caterpillar ∧
    RootSpanning (upperComponent k).species (upperComponent k).gene :=
  ⟨comb_cat (k+1), marked_spanning k k⟩

theorem upper_scores (k : ℕ) :
    2 * intermediates (comb (k+1)) (markedComb (k+1) k) = (k : ℤ) * (k+3) ∧
    2 * crossings (comb (k+1)) (markedComb (k+1) k) = (k : ℤ) * (k+3) ∧
    2 * loss (comb (k+1)) (markedComb (k+1) k) = (k : ℤ) * (k+5) := by
  have hm := (component_M_eq_iff (upperComponent k)).mpr (upper_spanning k)
  have hc := (component_C_eq_iff (upperComponent k)).mpr (upper_spanning k)
  have hl := (component_L_eq_iff (upperComponent k)).mpr (upper_spanning k)
  simp only [upperComponent, marked_size, Nat.cast_add, Nat.cast_ofNat] at hm hc hl
  constructor
  · nlinarith
  constructor <;> nlinarith

/-- A common extra pendant taxon contributes no score in either tree. -/
theorem common_pendant_step (g s : Tree ℕ) (h : SameTaxa g s) (x : ℕ)
    (hx : x ∉ s.labels) :
    intermediates (fork (leaf x) s) (fork (leaf x) g) = intermediates s g := by
  have shift : ∀ t : Tree ℕ, t.labels ⊆ s.labels → t.Good →
      intermediates (fork (leaf x) s) t = intermediates s t := by
    intro t ht gt
    induction t with
    | leaf => simp [intermediates]
    | fork a b ia ib =>
        rcases gt with ⟨ga, gb, hd⟩
        have hA : a.labels ⊆ s.labels := Finset.subset_union_left.trans ht
        have hB : b.labels ⊆ s.labels := Finset.subset_union_right.trans ht
        have dep (A : Finset ℕ) (ha : A.Nonempty) (hs : A ⊆ s.labels) :
            (fork (leaf x) s).rootDepth A = 1 + s.rootDepth A := by
          have hnot : ¬ A ⊆ {x} := by
            intro he
            obtain ⟨y, hy⟩ := ha
            have hyx : y = x := by simpa using he hy
            subst y
            exact hx (hs hy)
          simp [rootDepth, labels, hnot, hs]
        have dl := dep a.labels (labels_nonempty a) hA
        have dr := dep b.labels (labels_nonempty b) hB
        have dp := dep (a.labels ∪ b.labels) (labels_nonempty (fork a b)) ht
        rw [intermediates, ia hA ga, ib hB gb, dl, dr, dp, intermediates]
        simp only [edgeInterior, Nat.cast_add, Nat.cast_one, Nat.add_left_cancel_iff]
        ring
  have sh := shift g (by rw [h.2.2]) h.1
  have hgx : x ∉ g.labels := by simpa only [h.2.2] using hx
  have allgood : (fork (leaf x) s).Good := by
    exact ⟨trivial, h.2.1, by simpa [labels] using hx⟩
  have dr : (fork (leaf x) s).rootDepth ({x} ∪ g.labels) = 0 := by
    rw [h.2.2]
    exact rootDepth_self _ allgood
  have dg : (fork (leaf x) s).rootDepth g.labels = 1 := by
    have notone : ¬ g.labels ⊆ {x} := by
      intro he
      obtain ⟨a, ha⟩ := labels_nonempty g
      have hax : a = x := by simpa using he ha
      subst a
      exact hgx ha
    rw [rootDepth]
    simp only [labels, notone, ↓reduceIte]
    simp [h.2.2, rootDepth_self s h.2.1]
  simp only [intermediates, labels, sh, dr, dg]
  simp [rootDepth, labels, edgeInterior]

end RFEnvelopes.Tree
