module

public import QuartetBlob.Circle

set_option autoImplicit false

@[expose] public section

namespace QuartetBlobProof

open QuartetBlob

variable {n : ℕ}

open Finset

lemma mem_star (g a b : Gap n) (e : Key n) : e ∈ star g a b ↔ nontrivial e ∧
    ((e.1 = g ∧ closedArc a b e.2) ∨ (e.2 = g ∧ closedArc a b e.1)) := by
  classical
  simp [QuartetBlob.star]

lemma divide (a b g : Gap n) (h : closedArc a b g) (w : Gap n) :
    closedArc a g w ∨ closedArc g b w ↔ closedArc a b w := by
  unfold closedArc Gap at *
  split_ifs at * <;> omega

lemma cut_arc (a b g : Gap n) (hg : halfOpenArc a b g) (x : Gap n) (hx : x ∈ cutOptions g) :
    closedArc a b x := by
  have := succ_cases g
  simp only [cutOptions,mem_insert,mem_singleton] at hx
  unfold closedArc halfOpenArc Gap at *
  split_ifs at * <;> omega

lemma star_divide (a b g : Gap n) (hg : closedArc a b g) :
    star g a g ∪ star g g b = star g a b := by
  ext e
  simp only [mem_union,mem_star,← divide a b g hg]
  tauto

lemma switch_simplify (b : Theta n) (x y : Gap n)
    (p : x ∈ cutOptions b.hybridA) (q : y ∈ cutOptions b.hybridB) :
    switchSplits b x y = star x b.u b.v ∪ star y b.v b.u ∪ addedChord x y := by
  unfold switchSplits
  rw [star_divide _ _ _ (cut_arc _ _ _ b.firstOnArc _ p),union_assoc (star x _ _),
    star_divide _ _ _ (cut_arc _ _ _ b.secondOnArc _ q)]

lemma cut_in (g : Gap n) : g ∈ cutOptions g := by simp [cutOptions]

theorem theta_switch_union (b : Theta n) :
    displayedThetaSplits b = thetaFingerprint b := by
  ext e
  simp only [displayedThetaSplits,thetaFingerprint,mem_biUnion,mem_union]
  constructor
  · rintro ⟨⟨x,y⟩,h,h'⟩
    obtain ⟨p,q⟩ := mem_product.mp h
    rw [switch_simplify b x y p q,mem_union,mem_union] at h'
    rcases h' with (h'|h')|h'
    · exact Or.inl (Or.inl ⟨x,p,h'⟩)
    · exact Or.inl (Or.inr ⟨y,q,h'⟩)
    exact Or.inr ⟨(x,y),h,h'⟩
  rintro ((⟨x,p,h⟩|⟨y,q,h⟩)|⟨⟨x,y⟩,k,h⟩)
  · exact ⟨(x,b.hybridB),mem_product.mpr ⟨p,cut_in _⟩,by
      rw [switch_simplify _ _ _ p (cut_in _),mem_union,mem_union]
      exact Or.inl (Or.inl h)⟩
  · exact ⟨(b.hybridA,y),mem_product.mpr ⟨cut_in _,q⟩,by
      rw [switch_simplify _ _ _ (cut_in _) q,mem_union,mem_union]
      exact Or.inl (Or.inr h)⟩
  obtain ⟨p,q⟩ := mem_product.mp k
  exact ⟨(x,y),k,by rw [switch_simplify _ _ _ p q,mem_union]; exact Or.inr h⟩

theorem different_center_overlap (g h a b c d : Gap n) (hne : g ≠ h) :
    star g a b ∩ star h c d ⊆ {key g h} := by
  intro e he
  rw [mem_inter,mem_star,mem_star] at he
  rw [mem_singleton,Prod.ext_iff]
  have h := he.1.1.1
  unfold key
  simp only [min_def,max_def]
  unfold Gap at *
  split_ifs <;> omega

theorem same_endpoint_overlap (u v : Gap n) (hlt : u < v) (g : Gap n)
    (hg : g = u ∨ g = v) :
    star g u v ∩ star g v u ⊆ {key u v} := by
  intro e he
  rw [mem_inter,mem_star,mem_star] at he
  have h := he.1.1.1
  rw [mem_singleton,Prod.ext_iff]
  simp only [key,min_eq_left hlt.le,max_eq_right hlt.le]
  unfold closedArc at he
  unfold Gap at *
  split_ifs at he <;> omega

theorem fingerprint_cardinality_check (chosen target : Finset (Key n)) :
    chosen.card = target.card ∧ (chosen ∩ target).card = target.card ↔ chosen = target := by
  constructor
  · rintro ⟨p,q⟩
    have h := eq_of_subset_of_card_le (inter_subset_left (s₁ := chosen) (s₂ := target))
      (p.trans q.symm).le
    exact h.symm.trans (eq_of_subset_of_card_le inter_subset_right q.symm.le)
  rintro rfl
  simp

end QuartetBlobProof
