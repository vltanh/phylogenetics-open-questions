module

public import LocusQuartets.Geometry

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Species

open scoped NNReal

/-- A population on a species branch. The rate is per pair of lineages. -/
structure Population where
  duration : ℝ≥0
  rate : ℝ≥0
  time_pos : 0 < duration
  rate_pos : 0 < rate

def Population.units (e : Population) : ℝ≥0 := e.duration * e.rate

theorem Population.units_pos (e : Population) : 0 < e.units :=
  mul_pos e.time_pos e.rate_pos

/-- Both incident descending branches of a speciation carry populations.
A stem above the root, if present, is supplied by the coalescent horizon. -/
inductive Tree (α : Type*)
  | leaf (a : α)
  | fork (l : Tree α) (e : Population) (r : Tree α) (f : Population)

variable {α : Type*}

namespace Tree

/-- All species sampled at time zero with root age `H`. -/
def Synchronous : Tree α → ℝ≥0 → Prop
  | leaf _, H => H = 0
  | fork l e r f, H => ∃ x y, l.Synchronous x ∧ r.Synchronous y ∧
      x + e.duration = H ∧ y + f.duration = H

variable [DecidableEq α]

def tips : Tree α → Finset α
  | leaf a => {a}
  | fork l _ r _ => l.tips ∪ r.tips

def Valid : Tree α → Prop
  | leaf _ => True
  | fork l _ r _ => l.Valid ∧ r.Valid ∧ Disjoint l.tips r.tips

theorem tips_nonempty (t : Tree α) : t.tips.Nonempty := by
  induction t with
  | leaf => exact Finset.singleton_nonempty _
  | fork l e r f ih _ => exact ih.mono Finset.subset_union_left

/-- The descendant species label each branch. The two branches adjacent
to the root occur separately. -/
def branches : Tree α → List (Finset α × Population)
  | leaf _ => []
  | fork l e r f => (l.tips,e) :: (r.tips,f) :: (l.branches ++ r.branches)

def marks (t : Tree α) (M : Finset α) := t.tips ∩ M

def count (t : Tree α) (M : Finset α) := (t.marks M).card

theorem count_le (t : Tree α) (M : Finset α) : t.count M ≤ t.tips.card :=
  Finset.card_le_card Finset.inter_subset_left

theorem count_mono (t : Tree α) (M : Finset α) : t.count M ≤ M.card :=
  Finset.card_le_card Finset.inter_subset_right

variable {l r t : Tree α} {e f : Population} {M : Finset α}

theorem card_fork (hd : Disjoint l.tips r.tips) :
    (fork l e r f).tips.card = l.tips.card + r.tips.card :=
  Finset.card_union_of_disjoint hd

theorem count_fork (hd : Disjoint l.tips r.tips) (M : Finset α) :
    (fork l e r f).count M = l.count M + r.count M := by
  simp only [count, marks, tips, Finset.union_inter_distrib_right]
  exact Finset.card_union_of_disjoint
    (hd.mono Finset.inter_subset_left Finset.inter_subset_left)

/-- Weight of branches supporting a pair among the selected species. -/
def lengthFor (w : Population → ℝ≥0) (M : Finset α) : Tree α → ℝ
  | leaf _ => 0
  | fork l e r f => l.lengthFor w M + (if l.count M = 2 then (w e : ℝ) else 0) +
      (r.lengthFor w M + (if r.count M = 2 then (w f : ℝ) else 0))

def span (t : Tree α) (M : Finset α) := t.lengthFor Population.units M

theorem length_sum (t : Tree α) (w : Population → ℝ≥0) (M : Finset α) :
    t.lengthFor w M = (t.branches.map (fun b =>
      if (b.1 ∩ M).card = 2 then (w b.2 : ℝ) else 0)).sum := by
  induction t with
  | leaf => rfl
  | fork l e r f ih jh =>
    simp only [lengthFor, ih, jh, branches, List.map_append, List.map_cons, List.sum_cons,
      List.sum_append, count, marks]
    ac_rfl

theorem length_nonneg (t : Tree α) (w : Population → ℝ≥0) (M : Finset α) :
    0 ≤ t.lengthFor w M := by
  induction t with
  | leaf => exact le_rfl
  | fork l e r f ih jh =>
    rw [lengthFor]
    exact add_nonneg (add_nonneg ih (by split <;> positivity))
      (add_nonneg jh (by split <;> positivity))

theorem small_length (hv : t.Valid) (h : t.count M ≤ 1) (w : Population → ℝ≥0) :
    t.lengthFor w M = 0 := by
  induction t with
  | leaf => rfl
  | fork l e r f ih jh =>
    obtain ⟨hl,hr,hd⟩ := hv
    rw [count_fork hd] at h
    have a : l.count M ≠ 2 := by omega
    have b : r.count M ≠ 2 := by omega
    simp [lengthFor, ih hl (by omega), jh hr (by omega), a, b]

/-- A selected set of at least three species determines a proper rooted
clade that meets the set in exactly two species. -/
theorem pair_branch (hv : t.Valid) (h : 3 ≤ t.count M) :
    ∃ b ∈ t.branches, (b.1 ∩ M).card = 2 := by
  induction t with
  | leaf a =>
    have h' := (leaf a).count_le M
    simp [tips] at h'
    omega
  | fork l e r f ih jh =>
    obtain ⟨hl,hr,hd⟩ := hv
    rw [count_fork hd] at h
    by_cases a : l.count M = 2
    · exact ⟨(l.tips,e), by simp [branches], a⟩
    by_cases b : r.count M = 2
    · exact ⟨(r.tips,f), by simp [branches], b⟩
    rcases show 3 ≤ l.count M ∨ 3 ≤ r.count M by omega with h | h
    · obtain ⟨g,hg,hg'⟩ := ih hl h
      exact ⟨g, by simp [branches, hg], hg'⟩
    · obtain ⟨g,hg,hg'⟩ := jh hr h
      exact ⟨g, by simp [branches, hg], hg'⟩

theorem weight_le {b : Finset α × Population} (hb : b ∈ t.branches)
    (hm : (b.1 ∩ M).card = 2) (w : Population → ℝ≥0) :
    (w b.2 : ℝ) ≤ t.lengthFor w M := by
  induction t with
  | leaf => simp [branches] at hb
  | fork l e r f ih jh =>
    have hl := l.length_nonneg w M
    have hr := r.length_nonneg w M
    have he : 0 ≤ if l.count M = 2 then (w e : ℝ) else 0 := by split <;> positivity
    have hf : 0 ≤ if r.count M = 2 then (w f : ℝ) else 0 := by split <;> positivity
    simp only [branches, List.mem_cons, List.mem_append] at hb
    rw [lengthFor]
    rcases hb with rfl | rfl | a | a
    · simp only [show l.count M = 2 from hm, ↓reduceIte]
      linarith
    · simp only [show r.count M = 2 from hm, ↓reduceIte]
      linarith
    · linarith [ih a]
    · linarith [jh a]

theorem span_pos (hv : t.Valid) (h : 3 ≤ t.count M) : 0 < t.span M := by
  obtain ⟨b,hb,hm⟩ := pair_branch hv h
  exact lt_of_lt_of_le (NNReal.coe_pos.mpr b.2.units_pos) (weight_le hb hm Population.units)

end Tree

/-- A species tree on a specified set of taxa, each sampled exactly once. -/
structure Full (α : Type*) [DecidableEq α] where
  tree : Tree α
  valid : tree.Valid
  covers : ∀ a, a ∈ tree.tips

variable [DecidableEq α]

theorem Full.marks (B : Full α) (M : Finset α) : B.tree.marks M = M :=
  Finset.inter_eq_right.mpr fun x _ => B.covers x

theorem Full.count (B : Full α) (M : Finset α) : B.tree.count M = M.card := by
  rw [Tree.count, B.marks]

end LocusQuartets.Species
