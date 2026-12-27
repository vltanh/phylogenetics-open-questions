module

public import TreeThresholds.HornDefs
public import TreeThresholds.Distance

set_option autoImplicit false

@[expose] public section

namespace TreeThresholdsDraft.Proof
open Finset Relation

variable {X : Type*} {h n : ℕ} {e f : Thresholds X}

lemma at_mono (k : ∀ t x y, e t x y → f t x y) {t : ℕ} {p : Label X}
    (hp : At e t p) : At f t p :=
  fun x hx y hy => k t x y (hp x hx y hy)

lemma above (he : ThresholdLaws e h) {t : ℕ} (ht : h ≤ t) (x y : X) : e t x y :=
  Nat.le_induction (motive:=fun t _ => e t x y) (he.2.1 x y)
    (fun k _ hv => he.2.2.2 k x y hv) t ht

variable [DecidableEq X] {i : Input X}

lemma sound (hf : ThresholdLaws f h) (hc : ThresholdConstraints i f) (n : ℕ) :
    ∀ t x y, Round i h n t x y → f t x y := by
  induction n with
  | zero =>
    intro t x y hr
    rw [Round] at hr
    rcases hr with rfl|ht
    · exact (hf.2.2.1 t).refl _
    exact above hf ht _ _
  | succ n ih =>
    intro t x y hr
    rw [Round] at hr
    cases hr with
    | keep h => exact ih _ _ _ h
    | refl => exact (hf.2.2.1 _).refl _
    | top ht => exact above hf ht _ _
    | reverse h => exact (hf.2.2.1 _).symm (ih _ _ _ h)
    | chain h k => exact (hf.2.2.1 _).trans (ih _ _ _ h) (ih _ _ _ k)
    | nest h => exact hf.2.2.2 _ _ _ (ih _ _ _ h)
    | contain r h a b => exact (hc.1 _ _ r).1 _ (at_mono ih h) _ a _ b
    | equal r l h a b => exact (hc.1 _ _ r).2.1 l _ (at_mono ih h) _ a _ b
    | strict r l h a b => exact ((hc.1 _ _ r).2.2 l).2 _ (at_mono ih h) _ a _ b
    | apart r a b h j =>
      have k := (hc.2.1 _ _ r _ a _ b).2 _ (ih _ _ _ h)
      rcases j with ⟨f,g⟩|⟨f,g⟩
      · exact k.1 _ f _ g
      exact k.2 _ f _ g
    | compare r ha hb a b => exact hc.2.2 _ _ r _ (at_mono ih ha) (at_mono ih hb) _ a _ b

lemma rounds_safe (hf : ThresholdLaws f h) (hc : ThresholdConstraints i f) (n : ℕ) :
    Safe i (Round i h n) := by
  have k := sound hf hc n
  refine ⟨fun x y hx => (hf.1 x y).mp (k 0 x y hx),?_,?_⟩
  · exact fun _ _ r l h => ((hc.1 _ _ r).2.2 l).1 (at_mono k h)
  exact fun _ _ r _ a _ b h => (hc.2.1 _ _ r _ a _ b).1 (k _ _ _ h)

lemma complete (k : ∀ t x y, Derive i h e t x y → e t x y) (hs : Safe i e) :
    ThresholdLaws e h ∧ ThresholdConstraints i e := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_⟩
  · intro x y
    exact ⟨hs.1 x y,by rintro rfl; exact k _ _ _ .refl⟩
  · exact fun _ _ => k _ _ _ (.top le_rfl)
  · exact fun t => ⟨fun _ => k _ _ _ .refl,fun h => k _ _ _ (.reverse h),
      fun h g => k _ _ _ (.chain h g)⟩
  · exact fun _ _ _ h => k _ _ _ (.nest h)
  · intro p q r
    exact ⟨fun _ t _ a _ b => k _ _ _ (.contain r t a b),
      fun l _ t _ a _ b => k _ _ _ (.equal r l t a b),
      fun l => ⟨hs.2.1 _ _ r l,fun _ t _ a _ b => k _ _ _ (.strict r l t a b)⟩⟩
  · intro p q r x a y b
    exact ⟨hs.2.2 _ _ r _ a _ b,fun _ t => ⟨fun _ c _ d => k _ _ _ (.apart r a b t (.inl ⟨c,d⟩)),
      fun _ c _ d => k _ _ _ (.apart r a b t (.inr ⟨c,d⟩))⟩⟩
  exact fun _ _ r _ s t _ a _ b => k _ _ _ (.compare r s t a b)

end TreeThresholdsDraft.Proof
