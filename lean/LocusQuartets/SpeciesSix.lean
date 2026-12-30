module

public import LocusQuartets.SpeciesProjection
public import LocusQuartets.Six

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Species

open scoped NNReal
open Six (Taxon pairs)

/-- The two cherries have the same pendant populations and the same
stem population. The two root branches share an upper population length. -/
structure Layout where
  twig : Population
  stem : Population
  upper : Population

namespace Layout

variable (D : Layout)

def singleton : Population :=
  ⟨D.twig.duration + D.stem.duration, D.stem.rate,
    add_pos D.twig.time_pos D.stem.time_pos,D.stem.rate_pos⟩

def cherry (a b : Taxon) : Tree Taxon := .fork (.leaf a) D.twig (.leaf b) D.twig

def group (a b c : Taxon) : Tree Taxon :=
  .fork (D.cherry a b) D.stem (.leaf c) D.singleton

def tree : Tree Taxon := .fork (D.group 0 1 4) D.upper (D.group 2 3 5) D.upper

theorem valid : D.tree.Valid := by
  simp only [tree,group,cherry,Tree.Valid,Tree.tips]
  decide

theorem covers (x : Taxon) : x ∈ D.tree.tips := by
  simp only [tree,group,cherry,Tree.tips]
  revert x
  decide

def full : Full Taxon := ⟨D.tree,D.valid,D.covers⟩

theorem synch : D.tree.Synchronous (D.twig.duration + D.stem.duration + D.upper.duration) := by
  have hc (a b : Taxon) : (D.cherry a b).Synchronous D.twig.duration :=
    ⟨0,0,rfl,rfl,zero_add _,zero_add _⟩
  have hg (a b c : Taxon) : (D.group a b c).Synchronous (D.twig.duration + D.stem.duration) :=
    ⟨_,0,hc a b,rfl,rfl,zero_add _⟩
  exact ⟨_,_,hg 0 1 4,hg 2 3 5,rfl,rfl⟩

theorem cherry_A : D.tree.Branch ({0,1} : Set Taxon) := by
  apply Tree.branch_fork.mpr
  left
  right
  apply Tree.branch_fork.mpr
  left
  left
  simp [cherry,Tree.tips]

theorem cherry_C : D.tree.Branch ({2,3} : Set Taxon) := by
  apply Tree.branch_fork.mpr
  right
  right
  apply Tree.branch_fork.mpr
  left
  left
  simp [cherry,Tree.tips]

theorem true_tree : Six.TrueTree D.full.topology := by
  constructor
  · rintro (_ | _)
    · exact ⟨by decide, (D.full.edge_iff _).mpr (.inl D.cherry_A)⟩
    · exact ⟨by decide, (D.full.edge_iff _).mpr (.inl D.cherry_C)⟩
  · apply (D.full.edge_iff _).mpr
    left
    apply Tree.branch_fork.mpr
    left
    left
    ext i
    simp [group,cherry,Tree.tips]

theorem topology_eq {B : Six.Tree} (hb : Six.TrueTree B) : D.full.topology = B :=
  Six.unique_true D.true_tree hb

private theorem leaf_count (a : Taxon) (M : Finset Taxon) :
    (Tree.leaf a).count M ≤ 1 :=
  (Tree.leaf a).count_le M |>.trans (by simp [Tree.tips])

private theorem cherry_zero (a b : Taxon) (M : Finset Taxon) :
    (D.cherry a b).span M = 0 := by
  have hi : (Tree.leaf a).count M ≠ 2 := by have := leaf_count a M; omega
  have hj : (Tree.leaf b).count M ≠ 2 := by have := leaf_count b M; omega
  simp [Tree.span,Tree.lengthFor,cherry,hi,hj]

private theorem group_span (a b c : Taxon) (M : Finset Taxon) :
    (D.group a b c).span M =
      if (D.cherry a b).count M = 2 then (D.stem.units : ℝ) else 0 := by
  have hc : (Tree.leaf c).count M ≠ 2 := by have := leaf_count c M; omega
  have hz := D.cherry_zero a b M
  unfold Tree.span at *
  rw [group,Tree.lengthFor,hz]
  simp [hc,Tree.lengthFor]

/-- The species quartet has one contribution from each complete cherry
and both upper branches exactly when the upper split is balanced. -/
theorem span_eq (f : Frame Taxon) :
    D.tree.span (focus f) =
      (if (D.cherry 0 1).count (focus f) = 2 then (D.stem.units : ℝ) else 0) +
      (if (D.cherry 2 3).count (focus f) = 2 then (D.stem.units : ℝ) else 0) +
      (if (D.group 0 1 4).count (focus f) = 2 then 2 * (D.upper.units : ℝ) else 0) := by
  have h₁ := D.full.count (focus f)
  rw [focus_card] at h₁
  change D.tree.count (focus f) = 4 at h₁
  rw [tree, Tree.count_fork D.valid.2.2] at h₁
  have h₂ : (D.group 2 3 5).count (focus f) = 2 ↔
      (D.group 0 1 4).count (focus f) = 2 := by omega
  have ha := D.group_span 0 1 4 (focus f)
  have hb := D.group_span 2 3 5 (focus f)
  unfold Tree.span at ha hb ⊢
  rw [tree,Tree.lengthFor,ha,hb]
  simp only [h₂]
  split_ifs <;> ring

private theorem together_eq (x y : Taxon) :
    pairs.Together x y ↔ ({x,y} : Finset Taxon) = {0,1} ∨ ({x,y} : Finset Taxon) = {2,3} := by
  simp [Pairs.Together,Six.pairs,Bool.exists_bool]
  revert x y
  decide

private theorem complete {M : Finset Taxon} {a b : Taxon} (hab : a ≠ b) :
    (D.cherry a b).count M = 2 ↔ ({a,b} : Finset Taxon) ⊆ M := by
  have ht : (D.cherry a b).tips = {a,b} := by simp [cherry,Tree.tips]
  rw [Tree.count,Tree.marks,ht]
  constructor
  · intro h
    have he := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left (s₁ := {a,b}) (s₂ := M))
      (by rw [h,Finset.card_pair hab])
    exact Finset.inter_eq_left.mp he
  · intro h
    rw [Finset.inter_eq_left.mpr h,Finset.card_pair hab]

private theorem complete_iff {f : Frame Taxon} (hs : f.Shows D.full.topology) :
    pairs.Whole f ↔ (D.cherry 0 1).count (focus f) = 2 ∨ (D.cherry 2 3).count (focus f) = 2 := by
  have h₁ := D.complete (M := focus f) (a := 0) (b := 1) (by decide)
  have h₂ := D.complete (M := focus f) (a := 2) (b := 3) (by decide)
  rw [h₁,h₂,Pairs.Whole,together_eq,together_eq]
  constructor
  · have hx : ({f.x,f.y} : Finset Taxon) ⊆ focus f := by
      intro i hi
      simp [focus] at *
      grind
    have hz : ({f.z,f.w} : Finset Taxon) ⊆ focus f := by
      intro i hi
      simp [focus] at *
      grind
    grind
  · have good (a b : Taxon) (hab : a ≠ b) (h : D.tree.Branch ({a,b} : Set Taxon))
        (hm : ({a,b} : Finset Taxon) ⊆ focus f) : Side f {a,b} := by
      obtain ⟨e,he,hc⟩ := h
      have hu : e.1 = {a,b} := Finset.coe_injective (by rw [← hc]; simp)
      exact true_side hs ⟨Finset.card_pair hab,e,he,by rw [hu,Finset.inter_eq_left.mpr hm]⟩
    rintro (h | h)
    · rcases good 0 1 (by decide) D.cherry_A h with e | e
      · exact .inl (.inl e.symm)
      · exact .inr (.inl e.symm)
    · rcases good 2 3 (by decide) D.cherry_C h with e | e
      · exact .inl (.inr e.symm)
      · exact .inr (.inr e.symm)

theorem whole (ν : Counts Taxon) {f : Frame Taxon}
    (hw : pairs.Whole f) : D.stem.units ≤ (D.full.schedule ν f).internal := by
  rw [(D.full.spec ν f).1]
  change (D.stem.units : ℝ) ≤ D.tree.span (focus f)
  rw [D.span_eq]
  have h := (D.complete_iff (D.true_tree.1.shows hw)).mp hw
  split_ifs <;> first | omega | linarith [D.stem.units.coe_nonneg,D.upper.units.coe_nonneg]

theorem transversal (ν : Counts Taxon) {f : Frame Taxon} (hs : f.Shows D.full.topology)
    (hw : ¬pairs.Whole f) : (D.full.schedule ν f).internal = 2 * (D.upper.units : ℝ) := by
  rw [(D.full.spec ν f).1]
  change D.tree.span (focus f) = _
  rw [D.span_eq]
  obtain ⟨ha,hc⟩ := not_or.mp (mt (D.complete_iff hs).mpr hw)
  have h := D.full.count (focus f)
  rw [focus_card] at h
  change D.tree.count (focus f) = 4 at h
  obtain ⟨hl,hr,hd⟩ := D.valid
  have h₁ : (D.cherry 0 1).count (focus f) ≤ 2 :=
    ((D.cherry 0 1).count_le _).trans (by simp [cherry,Tree.tips])
  have h₂ : (D.cherry 2 3).count (focus f) ≤ 2 :=
    ((D.cherry 2 3).count_le _).trans (by simp [cherry,Tree.tips])
  have h₃ := leaf_count 4 (focus f)
  have h₄ := leaf_count 5 (focus f)
  have hg : (D.group 0 1 4).count (focus f) = 2 := by
    rw [tree,Tree.count_fork hd,group,group,Tree.count_fork hl.2.2,Tree.count_fork hr.2.2] at h
    rw [group,Tree.count_fork hl.2.2]
    omega
  simp [ha,hc,hg]


theorem whole_pairs (ν : Counts Taxon) {f : Frame Taxon} (hw : pairs.Whole f) :
    pairsIn (pairs.two f) * D.stem.units ≤ (D.full.schedule ν f).internal := by
  cases he : pairs.two f with
  | false => simpa [pairsIn] using D.whole ν hw
  | true =>
    have hn : ({f.x,f.y} : Finset Taxon) ≠ {f.z,f.w} := by
      intro h
      have hx : f.x ∈ ({f.z,f.w} : Finset Taxon) := h ▸ Finset.mem_insert_self _ _
      simp [f.xz,f.xw] at hx
    have hx : ({f.x,f.y} : Finset Taxon) ⊆ focus f := by simp [focus]
    have hz : ({f.z,f.w} : Finset Taxon) ⊆ focus f := by
      intro i hi
      simp [focus] at hi ⊢
      grind
    simp only [Pairs.two,decide_eq_true_eq,together_eq] at he
    have ha := (D.complete (M := focus f) (a := 0) (b := 1) (by decide)).mpr (by grind)
    have hc := (D.complete (M := focus f) (a := 2) (b := 3) (by decide)).mpr (by grind)
    rw [(D.full.spec ν f).1]
    change (2 : ℝ) * D.stem.units ≤ D.tree.span (focus f)
    rw [D.span_eq]
    simp only [ha,hc,↓reduceIte]
    split <;> linarith [D.upper.units.coe_nonneg]

theorem transversal_faces (ν : Counts Taxon) {f : Frame Taxon} (hf : pairs.Faces f)
    (hw : ¬pairs.Whole f) : (D.full.schedule ν f).internal = 2 * (D.upper.units : ℝ) := by
  have h (g : Frame Taxon) (hg : g.Shows D.full.topology) (hn : ¬pairs.Whole g)
      (he : focus g = focus f) : (D.full.schedule ν f).internal = 2 * (D.upper.units : ℝ) := by
    rw [← D.transversal ν hg hn,(D.full.spec ν f).1,(D.full.spec ν g).1,he]
  rcases f.one_of D.full.topology with hs | hs | hs
  · exact D.transversal ν hs hw
  · apply h _ hs hf.1
    ext x
    simp [focus,Frame.cross]
    grind
  · apply h _ hs hf.2
    ext x
    simp [focus,Frame.cross,Frame.flip]
    grind

/-- Equal per-pair rate on the species tree of the proposal experiment. -/
def atRates (p : Rates) {t : ℝ} (ht : 0 < t) : Layout :=
  let s : 0 < p.upper t := by
    unfold Rates.upper Rates.first
    have := p.u_nonneg
    positivity
  let e := fun x (hx : 0 < x) =>
    Population.mk ⟨x,hx.le⟩ ⟨p.coal,p.coal_pos.le⟩ hx p.coal_pos
  ⟨e (t^3) (by positivity),e t ht,e _ s⟩

theorem atRates_height (p : Rates) {t : ℝ} (ht : 0 < t) :
    ∃ H, (atRates p ht).tree.Synchronous H ∧ (H : ℝ) = p.height t := by
  refine ⟨_,(atRates p ht).synch,?_⟩
  change t^3 + t + p.upper t = _
  unfold Rates.height
  ring

theorem atRates_whole (p : Rates) {t : ℝ} (ht : 0 < t) (ν : Counts Taxon)
    {f : Frame Taxon} (hw : pairs.Whole f) :
    pairsIn (pairs.two f) * p.coal * t ≤ ((atRates p ht).full.schedule ν f).internal := by
  rw [mul_assoc,mul_comm p.coal]
  exact (atRates p ht).whole_pairs ν hw

theorem atRates_transversal (p : Rates) {t : ℝ} (ht : 0 < t) (ν : Counts Taxon)
    {f : Frame Taxon} (hf : pairs.Faces f) (hw : ¬pairs.Whole f) :
    ((atRates p ht).full.schedule ν f).internal = 2 * p.coal * p.upper t := by
  rw [(atRates p ht).transversal_faces ν hf hw,mul_assoc,mul_comm p.coal]
  rfl

end Layout
end LocusQuartets.Species
