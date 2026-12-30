module

public import LocusQuartets.RootExpansion

@[expose] public noncomputable section

namespace LocusQuartets.Root.Birth

variable {m S k : ℕ} {t d : Tree}

/-- The score of an expanded subtree consists of its entering-lineage
score and the score internal to the daughter. An eligible exterior mark
has a single maternal copy. -/
theorem expand_score (hm : lineages 31 ⊆ lineages m) (hx : 0 ∈ lineages S)
    (hd : d.On (daughterMask m S)) (ht : t.On k) (agg : Bool) (s : Split) (e w : ℕ) :
    score (physical S) agg s (expand m S d t) e w =
      score (birth S) agg s t e w +
      if 4 ∈ lineages t.mask then
        score (physical S) agg s d (e + external S t) w
      else 0 := by
  induction ht generalizing e w with
  | leaf a ha =>
    obtain ⟨i,hi⟩ := Finset.card_eq_one.mp ha
    have he : 4 ∈ lineages a ↔ a = 16 := by
      rw [hi,Finset.mem_singleton]
      have h16 : lineages 16 = {4} := by decide +kernel
      rw [← lineages.injective.eq_iff (a := a) (b := 16),hi,h16,Finset.singleton_inj,eq_comm]
    simp only [expand_leaf_eq,Tree.mask,he,external,Nat.add_zero]
    split <;> simp only [score,Nat.zero_add]
  | @join n a b l r _ hdis _ hl hr ihl ihr =>
    rw [← hl.mask_eq,← hr.mask_eq] at hdis
    rw [expand_fork,score_ordered]
    simp only [score,expand_mask hd hl,expand_mask hd hr,expand_spec hm hx hdis,
      expand_colors hm,expand_choices hm,expand_accepts hm,ihl,ihr,Tree.mask,lineages_union,
      Finset.mem_union,external]
    by_cases h₁ : 4 ∈ lineages l.mask
    · have h₂ := Finset.disjoint_left.mp hdis h₁
      simp only [h₁,h₂,ite_true,ite_false,true_or,choices_no_daughter S h₂,Nat.mul_one,
        Nat.add_zero]
      split
      · rw [← Nat.add_assoc e,Nat.add_right_comm e]
        omega
      · simp only [Nat.add_zero]
        omega
    · by_cases h₂ : 4 ∈ lineages r.mask
      · simp only [h₁,h₂,ite_true,ite_false,false_or,choices_no_daughter S h₁,Nat.mul_one,
          Nat.add_zero]
        split
        · rw [← Nat.add_assoc e,Nat.add_right_comm e]
          omega
        · rw [Nat.add_zero,Nat.add_assoc]
      · simp only [h₁,h₂,ite_false,false_or,Nat.add_zero]

/-- A daughter anchor is eligible when at least three marks are in the
daughter and the speciation siblings provide every missing mark. -/
def eligible (S : ℕ) (t : Tree) : Bool :=
  decide (3 ≤ colors (birth S) 16 ∧ colors (birth S) 16 + external S t = 4)

theorem split_score (hm : lineages 31 ⊆ lineages m) (hx : 0 ∈ lineages S)
    (hd : d.On (daughterMask m S)) (ht : t.On m) (agg : Bool) (s : Split) :
    score (physical S) agg s (expand m S d t) 0 1 =
      score (birth S) agg s t 0 1 +
      if eligible S t then complete (physical S) agg s d else 0 := by
  have h₄ : 4 ∈ lineages t.mask := by rw [ht.mask_eq]; exact (slots hm).2.2.2.2
  have hb := (external_bound S ht h₄).trans (colors_le _ _)
  have he : colors (physical S) d.mask = colors (birth S) 16 := by
    rw [hd.mask_eq,← expand_daughter,expand_colors hm]
  rw [expand_score hm hx hd ht,ite_eq_left h₄,Nat.zero_add,complete,he]
  congr 1
  split
  next h =>
    rw [eligible,decide_eq_true_eq] at h
    rw [show 4 - colors (birth S) 16 = external S t by omega]
  next h =>
    rw [eligible,decide_eq_true_eq] at h
    by_cases hn : colors (birth S) 16 ≤ 2
    · exact Kingman.score_small _ _ _ _ (he.le.trans hn) _ _
    · exact score_incomplete _ _ _ _ _ _ (by omega)

end LocusQuartets.Root.Birth
