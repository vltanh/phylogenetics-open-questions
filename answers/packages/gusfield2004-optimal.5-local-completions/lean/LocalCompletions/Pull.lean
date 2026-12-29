module

public import LocalCompletions.Link

set_option autoImplicit false

@[expose] public section

open LocalCompletionsChallenge

namespace LocalCompletions

variable {R C T D : Type*}

variable {X : Complete R C} {f : T → R} {g : D → C} {i j u v : D}

theorem image_edge (e : Conflict (pull X f g) i j) : Conflict X (g i) (g j) := by
  intro k
  obtain ⟨r, hr⟩ := e k
  exact ⟨f r, hr⟩

theorem image_link (e : Linked (pull X f g) i j) : Linked X (g i) (g j) := by
  induction e with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (image_edge h)

theorem image_active (h : NontrivialAt (pull X f g) i) : NontrivialAt X (g i) := by
  obtain ⟨j, e⟩ := h
  exact ⟨g j, image_edge e⟩

theorem pull_witness {Q : Set R} (h : SameWitness X (g i) (g j) Q) :
    SameWitness (pull X f g) i j (f ⁻¹' Q) := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, fun t => hk (f t)⟩

theorem swap_witness {Q : Set R} {a b : C} (h : SameWitness X a b Q) :
    SameWitness X b a Q := by
  obtain ⟨k, hk⟩ := h
  have ex : ∃ l, required l = (required k).swap := by
    fin_cases k
    · exact ⟨1,rfl⟩
    · exact ⟨0,rfl⟩
    · exact ⟨2,rfl⟩
  obtain ⟨l, hl⟩ := ex
  refine ⟨l, fun r => ?_⟩
  rw [hk, hl]
  exact Prod.swap_injective.eq_iff.symm

theorem has_witness {Q : Set R} {a b : C} (h : SameWitness X a b Q) (e : Conflict X a b) :
    Q.Nonempty := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨r, hr⟩ := e k
  exact ⟨r, (hk r).mpr hr⟩

variable [LinearOrder C]

theorem witnesses (h : SongGood X) {c : C} (hc : NontrivialAt X c) :
    ∃ Q, ∀ a b, Linked X c a → Conflict X a b → SameWitness X a b Q := by
  obtain ⟨Q, _, hw⟩ := (h c hc).2
  refine ⟨Q, fun a b ha e => ?_⟩
  rcases (distinct e).lt_or_gt with lt | gt
  · exact hw a b ha lt e
  · exact swap_witness (hw b a (ha.tail e) gt (flipEdge e))

theorem survives (h : SongGood X) (hi : NontrivialAt (pull X f g) i)
    (hu : NontrivialAt (pull X f g) u) (hl : Linked X (g i) (g u)) :
    Linked (pull X f g) i u := by
  obtain ⟨Q, hw⟩ := witnesses h (image_active hi)
  obtain ⟨j, hj⟩ := hi
  obtain ⟨v, hv⟩ := hu
  exact cross_link hj hv (pull_witness (hw _ _ .refl (image_edge hj)))
    (pull_witness (hw _ _ hl (image_edge hv)))

variable [LinearOrder D]

theorem pull_good (h : SongGood X) (f : T → R) (g : D → C) (hg : Monotone g) :
    SongGood (pull X f g) := by
  intro c hc
  have ha := image_active hc
  obtain ⟨Q, hw⟩ := witnesses h ha
  refine ⟨?_, f ⁻¹' Q, ?_, fun i j li _ e => pull_witness (hw _ _ (image_link li) (image_edge e))⟩
  · intro i j u v li lu ij uv ei eu
    exact hg.reflect_lt ((h _ ha).1 _ _ _ _ (image_link li) (image_link lu)
      (lt_of_le_of_ne (hg ij.le) (distinct (image_edge ei)))
      (lt_of_le_of_ne (hg uv.le) (distinct (image_edge eu))) (image_edge ei) (image_edge eu))
  · obtain ⟨j,hj⟩ := hc
    exact has_witness (pull_witness (hw _ _ .refl (image_edge hj))) hj

end LocalCompletions
