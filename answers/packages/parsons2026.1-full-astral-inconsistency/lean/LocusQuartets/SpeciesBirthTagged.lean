module

public import LocusQuartets.RootCounting
public import LocusQuartets.RootTags

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Species

open Root
open scoped Classical

/-- The locus history. Each surviving copy has a unique leaf index and a
species label. A fork is either a duplication or a species divergence.
Lost lineages leave no mark in the gene tree. -/
inductive Locus (α : Type*) where
  | leaf (index : ℕ) (species : α)
  | loss
  | fork (duplication : Bool) (left right : Locus α)

namespace Locus

variable {α : Type*} [DecidableEq α]

def genes : Locus α → Finset ℕ
  | .leaf i _ => {i}
  | .loss => ∅
  | .fork _ l r => l.genes ∪ r.genes

def marks (a : α) : Locus α → Finset ℕ
  | .leaf i b => if b = a then {i} else ∅
  | .loss => ∅
  | .fork _ l r => l.marks a ∪ r.marks a

/-- The number of accepted birth and loss proposals. -/
def events : Locus α → ℕ
  | .leaf _ _ => 0
  | .loss => 1
  | .fork d l r => l.events + r.events + if d then 1 else 0

def Valid : Locus α → Prop
  | .leaf _ _ => True
  | .loss => True
  | .fork d l r => l.Valid ∧ r.Valid ∧ Disjoint l.genes r.genes ∧
      (d = false → ∀ a, l.marks a = ∅ ∨ r.marks a = ∅)

/-- The two leaves lie in opposite children of a duplication. -/
def Paralog (i j : ℕ) : Locus α → Prop
  | .leaf _ _ => False
  | .loss => False
  | .fork d l r => l.Paralog i j ∨ r.Paralog i j ∨ d = true ∧
      (i ∈ l.genes ∧ j ∈ r.genes ∨ j ∈ l.genes ∧ i ∈ r.genes)

variable {t : Locus α} {i j a b : ℕ}

omit [DecidableEq α] in
theorem Paralog.symm (h : t.Paralog i j) : t.Paralog j i := by
  induction t with
  | leaf => contradiction
  | loss => contradiction
  | fork d l r ih jh =>
    simp only [Paralog] at h ⊢
    tauto

theorem marks_subset (t : Locus α) (x : α) : t.marks x ⊆ t.genes := by
  induction t with
  | leaf i a => rw [marks,genes]; split <;> simp
  | loss => exact Finset.Subset.refl _
  | fork _ _ _ ih jh => exact Finset.union_subset_union ih jh

theorem Valid.repeated (h : t.Valid) {x : α} (hi : i ∈ t.marks x) (hj : j ∈ t.marks x)
    (hne : i ≠ j) : t.Paralog i j := by
  induction t with
  | leaf k a =>
    simp only [marks] at hi hj
    split at hi <;> rename_i he
    · rw [ite_eq_left he] at hj
      exact (hne ((Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm)).elim
    · contradiction
  | loss => contradiction
  | fork d l r ih jh =>
    obtain ⟨hl,hr,_,he⟩ := h
    simp only [marks,Finset.mem_union] at hi hj
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · exact Or.inl (ih hl hi hj)
    · refine Or.inr (Or.inr ⟨?_,Or.inl ⟨l.marks_subset x hi,r.marks_subset x hj⟩⟩)
      exact Bool.eq_true_of_not_eq_false fun hn => by
        rcases he hn x with e | e
        · rw [e] at hi; contradiction
        · rw [e] at hj; contradiction
    · refine Or.inr (Or.inr ⟨?_,Or.inr ⟨l.marks_subset x hj,r.marks_subset x hi⟩⟩)
      exact Bool.eq_true_of_not_eq_false fun hn => by
        rcases he hn x with e | e
        · rw [e] at hj; contradiction
        · rw [e] at hi; contradiction
    · exact Or.inr (Or.inl (jh hr hi hj))

theorem Valid.copies (h : t.Valid) (x : α) : (t.marks x).card ≤ t.events + 1 := by
  induction t with
  | leaf i a => simp [marks,events]; split <;> simp
  | loss => simp [marks,events]
  | fork d l r ih jh =>
    obtain ⟨hl,hr,_,he⟩ := h
    specialize ih hl
    specialize jh hr
    rw [marks,events]
    cases d
    · rcases he rfl x with e | e
      · rw [e,Finset.empty_union]; omega
      · rw [e,Finset.union_empty]; omega
    · exact (Finset.card_union_le _ _).trans (by simp; omega)

def pattern (t : Locus α) (f : Frame α) : Pattern where
  x := lineages.symm (t.marks f.x)
  y := lineages.symm (t.marks f.y)
  z := lineages.symm (t.marks f.z)
  w := lineages.symm (t.marks f.w)
  hidden a b := decide (∃ i ∈ lineages a, ∃ j ∈ lineages b, t.Paralog i j)

/-- The tag at an actual fork depends on all paralog pairs, including
those outside the focal quartet. -/
theorem Valid.tag (h : t.Valid) (f : Frame α) (hd : Disjoint (lineages a) (lineages b)) :
    spec (t.pattern f) a b = true ↔
      ∀ i ∈ lineages a, ∀ j ∈ lineages b, ¬ t.Paralog i j := by
  simp only [spec_iff,pattern,Equiv.apply_symm_apply,decide_eq_false_iff_not,not_exists,
    not_and]
  refine ⟨fun q => q.2.2.2.2.1, fun q => ?_⟩
  have hu (x : α) : Disjoint (lineages a) (t.marks x) ∨ Disjoint (lineages b) (t.marks x) := by
    by_cases ha : Disjoint (lineages a) (t.marks x)
    · exact Or.inl ha
    obtain ⟨i,hi,hm⟩ := Finset.not_disjoint_iff.mp ha
    exact Or.inr (Finset.disjoint_left.mpr fun j hj hn =>
      q i hi j hj (h.repeated hm hn fun he => Finset.disjoint_left.mp hd (he ▸ hi) hj))
  exact ⟨hu _,hu _,hu _,hu _,q,fun j hj i hi h' => q i hi j hj h'.symm⟩

end Locus

/-- One family, including its entire locus tree and a single gene
genealogy shared by all quartets. Inactive slots use no locus event. -/
structure Tagged (α : Type*) [DecidableEq α] (k : ℕ) where
  locus : Locus α
  valid : locus.Valid
  proposals : locus.events ≤ k
  genealogy : Option Root.Tree
  leaves : match genealogy with
    | none => locus.genes = ∅
    | some t => t.On (lineages.symm locus.genes)

namespace Tagged

variable {α : Type*} [DecidableEq α] {k : ℕ} (g : Tagged α k)

/-- The weight of the split displayed as xy | zw. -/
def weight (agg : Bool) (f : Frame α) : ℕ :=
  match g.genealogy with
  | none => 0
  | some t =>
    if agg then (locusClasses (g.locus.pattern f) .xy t).card
    else (eligibleCopies (g.locus.pattern f) .xy t).card

theorem bound (agg : Bool) (f : Frame α) : g.weight agg f ≤ (k+1)^4 := by
  have ht := g.leaves
  unfold weight
  cases he : g.genealogy with
  | none => exact Nat.zero_le _
  | some t =>
    rw [he] at ht
    have hs : (if agg then (locusClasses (g.locus.pattern f) .xy t).card
        else (eligibleCopies (g.locus.pattern f) .xy t).card) =
        score (g.locus.pattern f) agg .xy t 0 1 := by
      cases agg
      · exact (score_exclusion ht).symm
      · exact (score_locus ht).symm
    dsimp only
    rw [hs]
    refine (score_bound ht).trans ((copies_bound _ _).trans ?_)
    have hb (x : α) : (g.locus.marks x).card ≤ k+1 :=
      (g.valid.copies x).trans (Nat.succ_le_succ g.proposals)
    simp only [Locus.pattern,← lineages_card,Equiv.apply_symm_apply]
    rw [show (k+1)^4 = (k+1)*((k+1)*((k+1)*(k+1))) by ring]
    exact Nat.mul_le_mul (hb _) (Nat.mul_le_mul (hb _) (Nat.mul_le_mul (hb _) (hb _)))

end Tagged

end LocusQuartets.Species
