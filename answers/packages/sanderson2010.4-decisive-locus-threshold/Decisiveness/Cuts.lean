import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic

/-! Taxon coverage and partition crossings. The colour type is arbitrary.
For four colours, omitting one representative leaves exactly a triple. -/
namespace Decisiveness

variable {X L C : Type*} (hasTaxon : L → X → Prop)

def Crosses (colour : X → C) (l : L) : Prop :=
  ∀ j, ∃ x, colour x = j ∧ hasTaxon l x

def Face (rep : C → X) (i : C) (l : L) : Prop :=
  ∀ j, j ≠ i → hasTaxon l (rep j)

/-- A locus supports the triple and a taxon outside it. -/
def ExtendsFace (rep : C → X) (i : C) (l : L) : Prop :=
  Face hasTaxon rep i l ∧ ∃ x, hasTaxon l x ∧ ∀ j, j ≠ i → x ≠ rep j

/-- Every indexed family with all its codimension-one intersections inhabited
has a common taxon. The hypothesis is inherited by every subfamily. -/
def FaceIntersection (C : Type*) : Prop :=
  ∀ loci : C → L, (∀ i, ∃ x, ∀ j, j ≠ i → hasTaxon (loci j) x) →
    ∃ x, ∀ i, hasTaxon (loci i) x

/-- For any transversal of any partition, one of its faces has every
supporting locus crossing the partition. -/
theorem face_dominates (h : FaceIntersection hasTaxon C) (colour : X → C)
    (rep : C → X) (sectionRep : ∀ j, colour (rep j) = j) :
    ∃ i, ∀ l, Face hasTaxon rep i l → Crosses hasTaxon colour l := by
  classical
  by_contra! bad
  choose loci hasFace misses using bad
  obtain ⟨z, hz⟩ := h loci (fun i => ⟨rep i, fun j hji => hasFace j i (Ne.symm hji)⟩)
  apply misses (colour z)
  intro j
  by_cases e : j = colour z
  · exact ⟨z, e.symm, hz _⟩
  · exact ⟨rep j, sectionRep j, hasFace _ j e⟩

/-- Put each representative except i in a singleton class. -/
noncomputable def isolate (rep : C → X) (i : C) (x : X) : C := by
  classical
  exact if h : ∃ j, j ≠ i ∧ rep j = x then h.choose else i

theorem isolate_eq_of_ne {rep : C → X} {i j : C} {x : X}
    (hne : j ≠ i) (hc : isolate rep i x = j) : x = rep j := by
  classical
  unfold isolate at hc
  split at hc
  next h => exact hc ▸ h.choose_spec.2.symm
  next => exact False.elim (hne hc.symm)

theorem isolate_section {rep : C → X} (hinj : Function.Injective rep) (i j : C) :
    isolate rep i (rep j) = j := by
  classical
  unfold isolate
  split
  next h => exact hinj h.choose_spec.2
  next h =>
    by_contra ne
    exact h ⟨j, Ne.symm ne, rfl⟩

/-- The elementary cut counts exactly the loci covering a face together
with at least one additional taxon. No intersection assumption is used. -/
theorem isolate_crosses_iff {rep : C → X} (hinj : Function.Injective rep) (i : C) (l : L) :
    Crosses hasTaxon (isolate rep i) l ↔ ExtendsFace hasTaxon rep i l := by
  classical
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro j hj
      obtain ⟨x, hc, hx⟩ := h j
      rwa [← isolate_eq_of_ne hj hc]
    · obtain ⟨x, hc, hx⟩ := h i
      refine ⟨x, hx, ?_⟩
      intro j hj e
      subst x
      exact hj ((isolate_section hinj i j).symm.trans hc)
  · rintro ⟨face, x, hx, outside⟩ j
    by_cases hj : j = i
    · subst j
      refine ⟨x, ?_, hx⟩
      unfold isolate
      split
      next h => exact False.elim (outside _ h.choose_spec.1 h.choose_spec.2.symm)
      next => rfl
    · exact ⟨rep j, isolate_section hinj i j, face j hj⟩

/-- `size` can be a cardinality, a nonnegative weight, or a monotone quota.
Restricting the predicates to surviving indices also gives arbitrary erasures. -/
theorem quota_iff [Preorder W] (size : (L → Prop) → W)
    (monoSize : ∀ A B : L → Prop, (∀ l, A l → B l) → size A ≤ size B) (r : W)
    (h : FaceIntersection hasTaxon C) :
    (∀ colour : X → C, Function.Surjective colour → r ≤ size (Crosses hasTaxon colour)) ↔
    (∀ rep : C → X, Function.Injective rep → ∀ i, r ≤ size (ExtendsFace hasTaxon rep i)) := by
  classical
  constructor
  · intro hall rep hi i
    have hc := hall (isolate rep i) (fun j => ⟨rep j, isolate_section hi i j⟩)
    exact hc.trans (monoSize _ _ (fun l => (isolate_crosses_iff hasTaxon hi i l).mp))
  · intro faces colour onto
    choose rep hs using onto
    have hi : Function.Injective rep := fun a b e =>
      (hs a).symm.trans ((congrArg colour e).trans (hs b))
    obtain ⟨i, hface⟩ := face_dominates hasTaxon h colour rep hs
    exact (faces rep hi i).trans (monoSize _ _ (fun l hl => hface l hl.1))

/-- A concrete finite counting version, with any chosen surviving loci. -/
noncomputable def countOn (S : Finset L) (P : L → Prop) : ℕ := by
  classical
  exact (S.filter P).card

theorem countOn_mono (S : Finset L) {A B : L → Prop} (h : ∀ l, A l → B l) :
    countOn S A ≤ countOn S B := by
  classical
  exact Finset.card_le_card (Finset.monotone_filter_right S h)

theorem robust_iff (S : Finset L) (r : ℕ) (h : FaceIntersection hasTaxon C) :
    (∀ colour : X → C, Function.Surjective colour →
      r ≤ countOn S (Crosses hasTaxon colour)) ↔
    (∀ rep : C → X, Function.Injective rep → ∀ i,
      r ≤ countOn S (ExtendsFace hasTaxon rep i)) := by
  classical
  apply quota_iff hasTaxon (countOn S) _ r h
  intro A B imp
  exact Finset.card_le_card (Finset.monotone_filter_right S imp)

end Decisiveness
