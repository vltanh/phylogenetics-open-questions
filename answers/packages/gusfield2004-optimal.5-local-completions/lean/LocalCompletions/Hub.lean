module

public import LocalCompletions.StarDefs

set_option autoImplicit false

@[expose] public section

open LocalCompletionsChallenge

namespace LocalCompletions

variable {R C T D : Type*}

theorem four_orient {X : Complete R C} {i j : C} (z : C → Bool)
    (h : ∀ a b, ∃ r, (X r i, X r j) = (a,b)) : Conflict (orient X z) i j := by
  intro k
  obtain ⟨r, hr⟩ := h ((required k).1 ^^ z i) ((required k).2 ^^ z j)
  simp only [Prod.mk.injEq] at hr
  exact ⟨r, by simp [orient, hr.1, hr.2]⟩

variable {V : Type*} [LinearOrder V] {G : V → V → Prop} [DecidableRel G]
  {X : Complete (StarRow V) (WithTop V)} {z : WithTop V → Bool}

theorem fixed_bit (h : Completes (starMatrix G) X) (r : StarRow V) (i : WithTop V)
    {b : Bool} (hb : starMatrix G r i = some b) : X r i = b :=
  (h r i _ hb).symm

theorem diag (h : Completes (starMatrix G) X) (x : V) :
    X (data x) x = true ∧ X (data x) ⊤ = false :=
  ⟨fixed_bit h _ _ (by simp [starMatrix]), fixed_bit h _ _ rfl⟩

theorem arm_entry (h : Completes (starMatrix G) X) (x : V) (b : Bool) :
    X (arm x b) x = b ∧ X (arm x b) ⊤ = true :=
  ⟨fixed_bit h _ _ (by simp [starMatrix]), fixed_bit h _ _ rfl⟩

theorem arc_entry (h : Completes (starMatrix G) X) (irr : ∀ i, ¬G i i) {x y : V}
    (a : G x y) : X (data y) x = false := by
  have ne : x ≠ y := by rintro rfl; exact irr x a
  exact fixed_bit h _ _ (by simp [starMatrix, ne, a])

theorem hub_edge (h : Completes (starMatrix G) X) (z : WithTop V → Bool) (x : V) :
    Conflict (orient X z) x ⊤ := by
  apply four_orient
  intro a b
  cases b
  · cases a
    · exact ⟨none, Prod.ext (fixed_bit h _ _ rfl) (fixed_bit h _ _ rfl)⟩
    · exact ⟨data x, Prod.ext (diag h x).1 (diag h x).2⟩
  · exact ⟨arm x a, Prod.ext (arm_entry h x a).1 (arm_entry h x a).2⟩

theorem to_hub (h : Completes (starMatrix G) X) (z : WithTop V → Bool) (i : WithTop V) :
    Linked (orient X z) i ⊤ := by
  induction i using WithTop.recTopCoe with
  | top => exact .refl
  | coe x => exact ofEdge (hub_edge h z x)

theorem no_inner (h : Completes (starMatrix G) X) (ok : SongGood (orient X z)) (x y : V) :
    ¬ Conflict (orient X z) x y := by
  have aux (u v : V) (lt : u < v) (e : Conflict (orient X z) u v) : False := by
    have d := hub_edge h z v
    exact lt_irrefl (v : WithTop V)
      ((ok _ ⟨_,d⟩).1 _ _ _ _ .refl (ofEdge (flipEdge e))
        (WithTop.coe_lt_top v) (WithTop.coe_lt_coe.mpr lt) d e)
  intro ex
  rcases (distinct ex).lt_or_gt with lt | gt
  · exact aux x y (WithTop.coe_lt_coe.mp lt) ex
  · exact aux y x (WithTop.coe_lt_coe.mp gt) (flipEdge ex)

theorem one_gall [Nonempty V] [Fintype (WithTop V)]
    (h : Completes (starMatrix G) X) (z : WithTop V → Bool) :
    gallCount (orient X z) = 1 := by
  classical
  obtain ⟨x⟩ := ‹Nonempty V›
  obtain ⟨i,_⟩ := lead (X := orient X z) (i := ⊤) ⟨_, flipEdge (hub_edge h z x)⟩
  rw [first_card, Fintype.card_eq_one_iff]
  exact ⟨i, fun j => Subtype.ext (first_eq j.2 i.2
    ((to_hub h z j.1).trans (reverseLink (to_hub h z i.1))))⟩

end LocalCompletions
