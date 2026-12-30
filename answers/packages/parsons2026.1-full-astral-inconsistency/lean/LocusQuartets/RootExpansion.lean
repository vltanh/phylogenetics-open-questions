module

public import LocusQuartets.RootInherited

@[expose] public noncomputable section

namespace LocusQuartets.Root.Birth

open Kingman

/-- Restore the daughter subtree at slot 4 and label every mother by
her physical copy. -/
def expand (m S : ℕ) (d : Tree) : Tree → Tree :=
  decorate fun i => if i = 16 then d else .leaf (expandMask m S i)

variable {a b k m S : ℕ} {l r d t : Tree}

theorem ordered_on (hl : l.On a) (hr : r.On b)
    (hd : Disjoint (lineages a) (lineages b)) : (orderedJoin l r).On (a ||| b) := by
  have hne : a ≠ b := by
    intro e
    subst b
    rw [disjoint_self] at hd
    exact ((lineages_nonempty _).mpr hl.pos).ne_empty hd
  rw [orderedJoin,hl.mask_eq,hr.mask_eq]
  split
  next h => exact .join h hd (lineages_union _ _).symm hl hr
  next h =>
    exact .join (by omega) hd.symm ((Finset.union_comm _ _).trans (lineages_union a b).symm) hr hl

theorem score_ordered (p : Pattern) (agg : Bool) (s : Split) (l r : Tree) (e w : ℕ) :
    score p agg s (orderedJoin l r) e w = score p agg s (.join l r) e w := by
  unfold orderedJoin
  split
  · rfl
  · exact score_swap _ _ _ _ _ _ _

theorem expand_leaf_eq (m S : ℕ) (d : Tree) (a : ℕ) :
    expand m S d (.leaf a) = if a = 16 then d else .leaf (expandMask m S a) := rfl

theorem expand_fork (m S : ℕ) (d l r : Tree) :
    expand m S d (.join l r) = orderedJoin (expand m S d l) (expand m S d r) := rfl

theorem expand_on (hd : d.On (daughterMask m S)) (ht : t.On k) :
    (expand m S d t).On (expandMask m S k) := by
  induction ht with
  | leaf a ha =>
    obtain ⟨i,hi⟩ := Finset.card_eq_one.mp ha
    have he : a = 2^i := lineages.injective (by rw [hi]; simp [lineages])
    rw [expand_leaf_eq]
    split
    next h =>
      rw [h,expand_daughter]
      exact hd
    next h =>
      have hi4 : i ≠ 4 := fun e => h (he.trans (by rw [e]; rfl))
      exact .leaf _ (by rw [he,expand_leaf,block,ite_eq_right hi4,Finset.card_singleton])
  | join _ h hcov _ _ hl hr =>
    rw [expand_fork,← lineages.injective ((lineages_union _ _).trans hcov),expand_union]
    exact ordered_on hl hr (expand_disjoint _ _ h)

theorem expand_mask (hd : d.On (daughterMask m S)) (ht : t.On k) :
    (expand m S d t).mask = expandMask m S t.mask := by
  rw [(expand_on hd ht).mask_eq,ht.mask_eq]

/-- The external sibling clades meeting the daughter path at speciation
forks contribute one mark per represented species. -/
def external (S : ℕ) : Tree → ℕ
  | .leaf _ => 0
  | .join l r =>
    if 4 ∈ lineages l.mask then
      external S l + if spec (birth S) l.mask r.mask then colors (birth S) r.mask else 0
    else if 4 ∈ lineages r.mask then
      external S r + if spec (birth S) l.mask r.mask then colors (birth S) l.mask else 0
    else 0

theorem external_bound (S : ℕ) (ht : t.On k) (h : 4 ∈ lineages t.mask) :
    colors (birth S) 16 + external S t ≤ colors (birth S) t.mask := by
  induction ht with
  | leaf a ha =>
    obtain ⟨i,hi⟩ := Finset.card_eq_one.mp ha
    rw [Tree.mask,hi,Finset.mem_singleton] at h
    have he : a = 16 := lineages.injective (by rw [hi,← h]; decide +kernel)
    rw [external,Tree.mask,he,Nat.add_zero]
  | @join k a b l r _ _ _ _ _ hl hr =>
    rw [Tree.mask,lineages_union,Finset.mem_union] at h
    rw [external, Tree.mask]
    split
    next h₁ =>
      have := hl h₁
      split
      next hs => rw [spec_colors hs]; omega
      next =>
        have := colors_left (birth S) l.mask r.mask
        omega
    next h₁ =>
      have h₂ := h.resolve_left h₁
      have := hr h₂
      rw [ite_eq_left h₂]
      split
      next hs => rw [spec_colors hs]; omega
      next =>
        have := colors_right (birth S) l.mask r.mask
        omega

theorem choices_no_daughter (S : ℕ) (h : 4 ∉ lineages a) : choices (birth S) a = 1 := by
  have one (i : ℕ) : max 1 (size (a &&& carriers S i)) = 1 := by
    rw [← lineages_card,lineages_inter]
    apply max_eq_left
    refine le_trans (Finset.card_le_card (show lineages a ∩ lineages (carriers S i) ⊆ {i} from ?_))
      (Finset.card_singleton i).le
    intro j hj
    obtain ⟨ha,hj'⟩ := Finset.mem_inter.mp hj
    rw [Finset.mem_singleton]
    exact (mem_carriers.mp hj').resolve_right fun he => h (he.1 ▸ ha)
  simp only [choices,birth,one,Nat.mul_one]

end LocusQuartets.Root.Birth
