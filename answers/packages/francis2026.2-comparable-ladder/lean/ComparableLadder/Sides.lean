module

public import ComparableLadder.SidesDefs

@[expose] public section

namespace ComparableLadder

open scoped Classical

namespace Screen

variable {X W U : Finset ℕ} {R : Triples} {a b : ℕ}

theorem avoid (h : Screen X R a b W U) {c : ℕ} (hc : c ∈ W) : ¬ R a c b :=
  (h.W1 c hc a h.left h.not_left h.ne).2

theorem ne_left (h : Screen X R a b W U) {c : ℕ} (hc : c ∈ W) : c ≠ a :=
  fun he => h.not_left (he ▸ hc)

theorem ne_right (h : Screen X R a b W U) {c : ℕ} (hc : c ∈ W) : c ≠ b :=
  fun he => h.not_right (he ▸ hc)

theorem forced (h : Screen X R a b W U) (c : ℕ) (hc : c ∈ W) :
    W = X.filter fun x => x ≠ b ∧ (x = c ∨ ¬ R b c x) := by
  classical
  ext x
  simp only [Finset.mem_filter]
  refine ⟨fun hx => ⟨h.sub hx,h.ne_right hx,?_⟩,?_⟩
  · exact or_iff_not_imp_left.mpr fun he => h.W2 c hc x hx (Ne.symm he)
  · rintro ⟨hx,hxb,rfl|hr⟩
    · exact hc
    by_contra hout
    exact hr (h.W1 c hc x hx hout hxb).1

end Screen

namespace Sides
variable {X W U : Finset ℕ} {R : Triples} {a b : ℕ} (D : Sides X R b)

theorem label_below (i : Bool) : D.label i ∈ D.below i := D.incl i (D.member i)
theorem lab_in (i : Bool) : D.label i ∈ X := D.actual i (D.label_below i)
theorem lab_ne (i : Bool) : D.label i ≠ b :=
  fun he => D.rightOut i ((congrArg (fun z => z ∈ D.below i) he).mp (D.label_below i))

private theorem touches (h : Screen X R a b W U) (test : ∃ c ∈ W, c ∈ U) :
    ∃ i, a ∈ D.below i ∨ ∃ c ∈ W, c ∈ D.below i := by
  rcases D.locate with side|⟨i,m,hm,hmb,hmi,hout,hin,hs⟩
  · by_cases he : D.label false = a
    · exact ⟨false,Or.inl (he ▸ D.label_below false)⟩
    rcases side a h.left h.ne (D.leftSymm _ _ _ (h.all _ (D.lab_in _) he (D.lab_ne _))) with hx|hx
    · exact ⟨false,Or.inl hx⟩
    exact ⟨true,Or.inl hx⟩
  refine ⟨i,?_⟩
  by_cases ha : D.label i = a
  · exact Or.inl (ha ▸ D.label_below i)
  by_cases hw : D.label i ∈ W
  · exact Or.inr ⟨_,hw,D.label_below i⟩
  have hma : m ≠ a := by
    intro he
    exact hout (he.symm ▸ D.leftSymm _ _ _ (h.all _ (D.lab_in _) ha (D.lab_ne _)))
  have hmw : m ∉ W := fun hu => hout (h.W1 m hu _ (D.lab_in _) hw (D.lab_ne _)).1
  by_cases hy : R a (D.label i) m
  · exact Or.inl (hs a h.left h.ne hy)
  obtain ⟨c,hc,hu⟩ := test
  exact Or.inr ⟨c,hc,hs c (h.sub hc) (h.ne_right hc)
    (h.W4 _ (D.lab_in _) m hm hw hmw ha (D.lab_ne _) hma hmb hmi.symm hin hy c hu)⟩

private theorem opposite (h : Screen X R a b W U) (i : Bool) (ha : a ∈ D.below i) :
    D.label (!i) ∈ W := by
  obtain ⟨c,hc⟩ := h.nonempty
  by_contra hout
  have hrow := (h.W1 c hc _ (D.lab_in _) hout (D.lab_ne _)).1
  exact h.avoid hc (D.exchange i a c ha (h.sub hc) (h.ne_right hc) (h.ne_left hc).symm hrow)

private theorem as_label (h : Screen X R a b W U) (i : Bool) {c : ℕ}
    (hc : c ∈ W) (hi : c ∈ D.below i) : D.label (!i) = a := by
  by_contra hne
  have hrow := D.leftSymm _ _ _ (h.all _ (D.lab_in _) hne (D.lab_ne _))
  exact h.avoid hc (D.leftSymm _ _ _ (D.exchange i c a hi h.left h.ne (h.ne_left hc) hrow))

private theorem identify (h : Screen X R a b W U) (test : ∃ c ∈ W, c ∈ U) :
    ∃ i, D.label i = a ∧ D.label (!i) ∈ W := by
  obtain ⟨i,ha|⟨c,hc,hi⟩⟩ := D.touches h test
  · have hw := D.opposite h i ha
    have hu := D.as_label h (!i) hw (D.label_below _)
    rw [Bool.not_not] at hu
    exact ⟨i,hu,hw⟩
  have hu := D.as_label h i hc hi
  exact ⟨!i,hu,D.opposite h (!i) (hu ▸ D.label_below _)⟩

end Sides

theorem screened_side {U : Finset ℕ} (X : Finset ℕ) (R : Triples) (a b : ℕ) (W : Finset ℕ)
    (D : Sides X R b) (h : Screen X R a b W U) (test : ∃ c ∈ W, c ∈ U) :
    ∃ i, D.child i = a ∧ D.visible (!i) = W := by
  obtain ⟨i,ha,hw⟩ := D.identify h test
  refine ⟨i,(D.leaf i ?_).trans ha,?_⟩
  · intro x hx
    by_contra hn
    have hn' := ha ▸ hn
    have hx' := D.incl i hx
    have ne : x ≠ b := fun he => D.rightOut i (he ▸ hx')
    have hrow := D.leftSymm _ _ _ (h.all x (D.actual _ hx') hn' ne)
    rw [← ha] at hrow
    exact D.together i x hx hrow
  · ext x
    constructor
    · intro hx
      by_contra hn
      have hx' := D.incl _ hx
      have ne : x ≠ b := fun he => D.rightOut (!i) (he ▸ hx')
      exact D.together _ x hx (h.W1 _ hw x (D.actual _ hx') hn ne).1
    intro hx
    by_contra hn
    have ne : D.label (!i) ≠ x := fun he => hn (he ▸ D.member _)
    exact h.W2 _ hw x hx ne (D.split _ x (h.sub hx) hn (h.ne_right hx))

theorem side_recovery (X : Finset ℕ) (R : Triples) (a b : ℕ) (W : Finset ℕ)
    (D : Sides X R b) (h : Candidate X R a b W) :
    ∃ i, D.child i = a ∧ D.visible (!i) = W := by
  obtain ⟨c,hc⟩ := h.nonempty
  exact screened_side X R a b W D h ⟨c,hc,hc⟩

end ComparableLadder
