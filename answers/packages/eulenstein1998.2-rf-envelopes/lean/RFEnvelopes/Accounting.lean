import RFEnvelopes.TreeFacts
namespace RFEnvelopes.Tree
variable {α : Type*} [DecidableEq α]

/-- Strict path interiors, including zero-length image paths. -/
theorem edgeInterior_count {a b : ℕ} (h : a ≤ b) :
    edgeInterior a b = ((b - a - 1 : ℕ) : ℤ) := by
  unfold edgeInterior
  by_cases he : a = b
  · subst b
    simp
  · rw [if_neg he]
    omega

theorem event_accounting (s g : Tree α) :
    equalEdges s g = duplicates s g + doubleDup s g ∧
    duplicates s g = oneDup s g + doubleDup s g := by
  induction g with
  | leaf => simp [equalEdges, duplicates, doubleDup, oneDup]
  | fork l r il ir =>
      rcases il with ⟨ile, ild⟩
      rcases ir with ⟨ire, ird⟩
      by_cases el : s.rootDepth l.labels = s.rootDepth (l.labels ∪ r.labels) <;>
      by_cases er : s.rootDepth r.labels = s.rootDepth (l.labels ∪ r.labels) <;>
      simp [equalEdges, duplicates, doubleDup, oneDup, el, er, ile, ire, ild, ird] <;> omega

theorem derived_score_identities (s g : Tree α) :
    intermediates s g = crossings s g + doubleDup s g ∧
    crossings s g = dc s g + duplicates s g ∧
    intermediates s g = dc s g + duplicates s g + doubleDup s g := by
  have h := (event_accounting s g).2
  have hc : (duplicates s g : ℤ) = oneDup s g + doubleDup s g := by exact_mod_cast h
  simp only [crossings, dc, loss]
  omega

/-- Exact telescoping, proved from the actual LCA-depth expression rather than
an assumed bound on reconciliation scores. -/
theorem intermediate_energy (s g : Tree α) (hg : g.Good) :
    intermediates s g + depthSum s g + (s.rootDepth g.labels : ℤ) +
      2 * g.size - 2 = leafSum s g + equalEdges s g := by
  induction g with
  | leaf a => simp [intermediates, depthSum, size, leafSum, labels, equalEdges]
  | fork l r il ir =>
      rcases hg with ⟨gl, gr, hd⟩
      have hl := il gl
      have hr := ir gr
      rw [leafSum_fork _ _ _ hd]
      simp only [intermediates, depthSum, size, equalEdges, labels, Nat.cast_add]
      unfold edgeInterior
      by_cases el : s.rootDepth l.labels = s.rootDepth (l.labels ∪ r.labels) <;>
      by_cases er : s.rootDepth r.labels = s.rootDepth (l.labels ∪ r.labels) <;>
      simp only [el, er, eq_comm, if_true, if_false, Nat.cast_one, Nat.cast_zero] at * <;>
      omega

private theorem equalEdges_flag_bound (s g : Tree α) (hs : s.Good) (hg : g.Good)
    (hsub : g.labels ⊆ s.labels) :
    equalEdges s g + (if g.internal then 1 else 0) ≤ g.size - 1 := by
  induction g with
  | leaf => simp [equalEdges, internal, size]
  | fork l r il ir =>
      rcases hg with ⟨gl, gr, hd⟩
      have hL : l.labels ⊆ s.labels := Finset.subset_union_left.trans hsub
      have hR : r.labels ⊆ s.labels := Finset.subset_union_right.trans hsub
      have bl := il gl hL
      have br := ir gr hR
      have el : (if s.rootDepth l.labels = s.rootDepth (l.labels ∪ r.labels)
          then 1 else 0) ≤ (if l.internal then 1 else 0) := by
        cases l with
        | leaf x =>
            have hn := leaf_child_left_ne s r hs hd hsub
            simp only [labels, internal, hn, Bool.false_eq_true, ↓reduceIte, le_refl]
        | fork a b => simp only [internal]; split_ifs <;> omega
      have er : (if s.rootDepth r.labels = s.rootDepth (l.labels ∪ r.labels)
          then 1 else 0) ≤ (if r.internal then 1 else 0) := by
        cases r with
        | leaf x =>
            have hn := leaf_child_right_ne s l hs hd hsub
            simp only [labels, internal, hn, Bool.false_eq_true, ↓reduceIte, le_refl]
        | fork a b => simp only [internal]; split_ifs <;> omega
      have pl := size_pos l
      have pr := size_pos r
      simp only [equalEdges, internal, size, ↓reduceIte]
      omega

theorem equalEdges_bound (s g : Tree α) (hs : s.Good) (hg : g.Good)
    (hsub : g.labels ⊆ s.labels) (hn : 2 ≤ g.size) : equalEdges s g ≤ g.size - 2 := by
  have hb := equalEdges_flag_bound s g hs hg hsub
  have hi : g.internal = true := by
    cases g with
    | leaf => simp [size] at hn
    | fork => rfl
  simp only [hi, if_true] at hb
  omega

private theorem equalEdges_flag_exact (s g : Tree α) (hs : s.Good) (hg : g.Good)
    (hsub : g.labels ⊆ s.labels) (hspan : RootSpanning s g) :
    equalEdges s g + (if g.internal then 1 else 0) = g.size - 1 := by
  induction g with
  | leaf => simp [equalEdges, internal, size]
  | fork l r il ir =>
      rcases hg with ⟨gl, gr, hd⟩
      rcases hspan with ⟨hz, sl, sr⟩
      have hL : l.labels ⊆ s.labels := Finset.subset_union_left.trans hsub
      have hR : r.labels ⊆ s.labels := Finset.subset_union_right.trans hsub
      have bl := il gl hL sl
      have br := ir gr hR sr
      have el : (if s.rootDepth l.labels = s.rootDepth (l.labels ∪ r.labels)
          then 1 else 0) = (if l.internal then 1 else 0) := by
        cases l with
        | leaf x =>
            have hn := leaf_child_left_ne s r hs hd hsub
            simp only [labels, internal, hn, Bool.false_eq_true, ↓reduceIte, le_refl]
        | fork a b =>
            have hzl := sl.1
            simp only [labels] at hz
            simp only [labels, internal, hzl, hz, ↓reduceIte]
      have er : (if s.rootDepth r.labels = s.rootDepth (l.labels ∪ r.labels)
          then 1 else 0) = (if r.internal then 1 else 0) := by
        cases r with
        | leaf x =>
            have hn := leaf_child_right_ne s l hs hd hsub
            simp only [labels, internal, hn, Bool.false_eq_true, ↓reduceIte, le_refl]
        | fork a b =>
            have hzr := sr.1
            simp only [labels] at hz
            simp only [labels, internal, hzr, hz, ↓reduceIte]
      have pl := size_pos l
      have pr := size_pos r
      simp only [equalEdges, show (fork l r).internal = true from rfl, size, el, er, ↓reduceIte]
      omega

theorem equalEdges_exact (s g : Tree α) (hs : s.Good) (hg : g.Good)
    (hsub : g.labels ⊆ s.labels) (hspan : RootSpanning s g) (hn : 2 ≤ g.size) :
    equalEdges s g = g.size - 2 := by
  have hb := equalEdges_flag_exact s g hs hg hsub hspan
  have hi : g.internal = true := by
    cases g with
    | leaf => simp [size] at hn
    | fork => rfl
  simp only [hi, if_true] at hb
  omega

theorem same_size (g s : Tree α) (h : SameTaxa g s) : g.size = s.size := by
  rw [← card_labels g h.1, ← card_labels s h.2.1, h.2.2]

theorem same_energy (g s : Tree α) (h : SameTaxa g s) :
    intermediates s g + depthSum s g + 2 * g.size - 2 = s.sackin + equalEdges s g := by
  have he := intermediate_energy s g h.1
  have hz : s.rootDepth g.labels = 0 := by rw [h.2.2]; exact rootDepth_self s h.2.1
  have hl : leafSum s g = s.sackin := by
    unfold leafSum
    rw [h.2.2]
    exact leafSum_self s h.2.1
  simp only [hz, Nat.cast_zero, add_zero, hl] at he
  exact he

theorem component_M_bound (c : Component α) :
    2 * intermediates c.species c.gene ≤
      (c.gene.size : ℤ)^2 - c.gene.size - 2 := by
  have energy := same_energy c.gene c.species c.same
  have depth := depthSum_nonneg c.species c.gene
  have eqb := equalEdges_bound c.species c.gene c.same.2.1 c.same.1
    (by rw [c.same.2.2]) c.nontrivial
  have eqbz : (equalEdges c.species c.gene : ℤ) ≤ c.gene.size - 2 := by
    have hn := c.nontrivial
    omega
  have sb := sackin_bound c.species
  rw [← same_size c.gene c.species c.same] at sb
  nlinarith

theorem component_M_eq_iff (c : Component α) :
    2 * intermediates c.species c.gene =
      (c.gene.size : ℤ)^2 - c.gene.size - 2 ↔
    c.species.Caterpillar ∧ RootSpanning c.species c.gene := by
  have energy := same_energy c.gene c.species c.same
  have depth := depthSum_nonneg c.species c.gene
  have eqb := equalEdges_bound c.species c.gene c.same.2.1 c.same.1
    (by rw [c.same.2.2]) c.nontrivial
  have eqbz : (equalEdges c.species c.gene : ℤ) ≤ c.gene.size - 2 := by
    have hn := c.nontrivial
    omega
  have sb := sackin_bound c.species
  have hn := same_size c.gene c.species c.same
  rw [← hn] at sb
  constructor
  · intro h
    have hs : 2 * (c.species.sackin : ℤ) =
        (c.species.size : ℤ)^2 + c.species.size - 2 := by rw [← hn]; nlinarith
    have hd : depthSum c.species c.gene = 0 := by nlinarith
    exact ⟨(sackin_eq_iff c.species).mp hs,
      (depthSum_zero_iff c.species c.gene).mp hd⟩
  · rintro ⟨hs, hspan⟩
    have hS := (sackin_eq_iff c.species).mpr hs
    rw [← hn] at hS
    have hd := (depthSum_zero_iff c.species c.gene).mpr hspan
    have he := equalEdges_exact c.species c.gene c.same.2.1 c.same.1
      (by rw [c.same.2.2]) hspan c.nontrivial
    have hez : (equalEdges c.species c.gene : ℤ) = c.gene.size - 2 := by
      have hh := c.nontrivial
      omega
    nlinarith

theorem component_C_bound (c : Component α) :
    2 * crossings c.species c.gene ≤
      (c.gene.size : ℤ)^2 - c.gene.size - 2 := by
  have hb := component_M_bound c
  have hi := (derived_score_identities c.species c.gene).1
  have ht : (0 : ℤ) ≤ doubleDup c.species c.gene := by positivity
  omega

theorem component_L_bound (c : Component α) :
    2 * loss c.species c.gene ≤
      (c.gene.size : ℤ)^2 + c.gene.size - 6 := by
  have hb := component_M_bound c
  have he := equalEdges_bound c.species c.gene c.same.2.1 c.same.1
    (by rw [c.same.2.2]) c.nontrivial
  have ha := event_accounting c.species c.gene
  have ho : (oneDup c.species c.gene : ℤ) ≤ c.gene.size - 2 := by
    have hn := c.nontrivial
    omega
  unfold loss
  omega
end RFEnvelopes.Tree
