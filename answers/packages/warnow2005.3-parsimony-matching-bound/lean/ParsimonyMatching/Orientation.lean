module

public import ParsimonyMatching.Hierarchy

@[expose] public noncomputable section

open ParsimonyMatching Finset

namespace ParsimonyMatchingProof

variable {X : Type} [Fintype X] [DecidableEq X]
variable {s t u : Finset X} {f g : Finset (Finset X)}

@[simp] lemma mem_opposite {x : X} : x ∈ opposite s ↔ x ∉ s := by simp [opposite]

@[simp] lemma opposite_invol : opposite (opposite s) = s := by
  ext; simp

lemma card_opposite : (opposite s).card = Fintype.card X - s.card := by
  rw [opposite,card_sdiff_of_subset (subset_univ _),card_univ]

lemma comp_sym (h : compatible s t) : compatible t s := by
  unfold compatible at *
  grind [Disjoint.symm]

lemma comp_opp : compatible (opposite s) t ↔ compatible s t := by
  simp only [compatible,opposite_invol]
  tauto

lemma comp_refl (s : Finset X) : compatible s s :=
  Or.inr (Or.inl (disjoint_left.mpr fun _ hx => mem_opposite.mp hx))

lemma same_comp (h : sameSplit s t) : compatible s u ↔ compatible t u := by
  rcases h with rfl|rfl
  · rfl
  exact comp_opp.symm

lemma same_nontriv (h : sameSplit s t) : nontrivial s ↔ nontrivial t := by
  rcases h with rfl|rfl
  · rfl
  simp only [nontrivial,opposite_invol,and_comm]

lemma display_comp (hc : compatibleFamily f) (hs : displays f s) (ht : displays f t) :
    compatible s t := by
  obtain ⟨a,ha,h₁⟩ := hs
  obtain ⟨b,hb,h₂⟩ := ht
  exact (same_comp h₁).mpr (comp_sym ((same_comp h₂).mpr (hc _ hb _ ha)))

def side (r : X) (s : Finset X) := if r ∈ s then opposite s else s

def cap (r : X) := (univ : Finset X).erase r

lemma cap_card (r : X) : (cap r).card = Fintype.card X - 1 := by simp [cap]

lemma no_root (r : X) : r ∉ side r s := by by_cases h : r ∈ s <;> simp [side,h]

lemma side_same (r : X) (s : Finset X) : sameSplit s (side r s) := by
  unfold side sameSplit; split <;> simp

lemma side_eq (r : X) : sameSplit s t ↔ side r s = side r t := by
  constructor
  · rintro (rfl|rfl)
    · rfl
    by_cases h : r ∈ s <;> simp [side,h]
  intro h
  have hs := side_same r s
  have ht := side_same r t
  rw [h] at hs
  rcases hs with hs|hs <;> rcases ht with ht|ht
  · exact Or.inl (hs.trans ht.symm)
  · right; rw [hs,← ht,opposite_invol]
  · exact Or.inr (hs.trans ht.symm)
  · left; simpa using congrArg opposite (hs.trans ht.symm)

lemma nested_iff (r : X) : compatible s t ↔ nested (side r s) (side r t) := by
  have h₁ := (same_comp (u := t) (side_same r s))
  have h₂ := (same_comp (u := side r s) (side_same r t))
  rw [h₁]
  suffices compatible (side r s) (side r t) ↔ nested (side r s) (side r t) by
    rw [← this]; exact ⟨fun h => comp_sym (h₂.mp (comp_sym h)),fun h =>
      comp_sym (h₂.mpr (comp_sym h))⟩
  have hn : ¬ Disjoint (opposite (side r s)) (opposite (side r t)) :=
    fun h => disjoint_left.mp h (mem_opposite.mpr (no_root r)) (mem_opposite.mpr (no_root r))
  have hop (a b : Finset X) : Disjoint a (opposite b) ↔ a ⊆ b := by
    simp only [disjoint_left,mem_opposite,not_not,Finset.subset_iff]
  simp only [compatible,hn,or_false,hop,disjoint_comm (a := opposite _) (b := side _ _),
    nested]
  tauto

lemma oriented_criterion {r : X} (hr : r ∉ s) :
    nontrivial s ↔ s ⊆ cap r ∧ 2 ≤ s.card ∧ s ≠ cap r := by
  have hsc : s ⊆ cap r := fun x hx => mem_erase.mpr ⟨by rintro rfl; contradiction,mem_univ x⟩
  simp only [nontrivial,card_opposite,hsc,true_and]
  have hc := cap_card r
  constructor
  · rintro ⟨h₁,h₂⟩; exact ⟨h₁,by intro he; subst s; omega⟩
  rintro ⟨h₁,h₂⟩
  have := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsc,h₂⟩)
  exact ⟨h₁,by omega⟩

lemma oriented (r : X) (hs : nontrivial s) :
    side r s ⊆ cap r ∧ 2 ≤ (side r s).card ∧ side r s ≠ cap r :=
  (oriented_criterion (no_root r)).mp ((same_nontriv (side_same r s)).mp hs)

lemma orient_family (r : X) (hc : compatibleFamily f) (hs : ∀ s ∈ f, nontrivial s) :
    hierarchy (cap r) (f.image (side r)) := by
  constructor
  · intro u hu
    obtain ⟨s,h,rfl⟩ := mem_image.mp hu
    exact ⟨(oriented r (hs s h)).1,(oriented r (hs s h)).2.1⟩
  intro u hu v hv
  obtain ⟨s,h,rfl⟩ := mem_image.mp hu
  obtain ⟨t,i,rfl⟩ := mem_image.mp hv
  exact (nested_iff r).mp (hc _ h _ i)

lemma side_id {r : X} (h : s ⊆ cap r) : side r s = s :=
  ite_eq_right (show r ∉ s from fun h' => (mem_erase.mp (h h')).1 rfl)

lemma has_side (r : X) : displays f s ↔ side r s ∈ f.image (side r) := by
  simp only [displays,side_eq r,mem_image,eq_comm]

lemma binary_sat (r : X) (hx : 3 ≤ Fintype.card X) (hb : binarySystem f) :
    saturated (cap r) (insert (cap r) (f.image (side r))) := by
  obtain ⟨hc,hs,hu,hcard⟩ := hb
  have hr := cap_card r
  have h₁ := orient_family r hc hs
  have h₂ := hierarchy_insert h₁ Subset.rfl (show 2 ≤ (cap r).card by omega)
    (fun u h => Or.inr (Or.inl (h₁.1 _ h).1))
  obtain ⟨g,hg,hg'⟩ := saturated_extension h₂
  have hne : cap r ∉ f.image (side r) := by
    intro hm
    obtain ⟨a,ha,he⟩ := mem_image.mp hm
    exact (oriented r (hs _ ha)).2.2 he
  have hinj : Set.InjOn (side r) (f : Set (Finset X)) :=
    fun a ha b hb h => hu a ha b hb ((side_eq r).mpr h)
  have heq := eq_of_subset_of_card_le hg (by
    rw [saturated_card hg',card_insert_of_notMem hne,card_image_of_injOn hinj]
    omega)
  rw [heq]; exact hg'

end ParsimonyMatchingProof
