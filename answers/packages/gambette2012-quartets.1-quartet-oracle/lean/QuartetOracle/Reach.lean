module

public import QuartetOracle.Defs

@[expose] public section

namespace QuartetOracle

variable {V W : Type} {E : Graph V} {F : Graph W} {P R : V → Prop}
  {a b c : V}

theorem Reach.start (h : Reach E P a b) : P a := by
  induction h with
  | refl h => exact h
  | tail _ _ _ ih => exact ih

theorem Reach.finish (h : Reach E P a b) : P b := by
  cases h with
  | refl h => exact h
  | tail _ _ h => exact h

theorem Reach.trans (h : Reach E P a b) (h' : Reach E P b c) : Reach E P a c := by
  induction h' with
  | refl _ => exact h
  | tail _ he hp ih => exact .tail ih he hp

theorem Reach.edge (ha : P a) (hab : E a b) (hb : P b) : Reach E P a b :=
  .tail (.refl ha) hab hb

theorem Reach.mono (h : Reach E P a b) (hPR : ∀ x, P x → R x) : Reach E R a b := by
  induction h with
  | refl h => exact .refl (hPR _ h)
  | tail _ he hp ih => exact .tail ih he (hPR _ hp)

theorem Reach.map (h : Reach E P a b) (f : V → W) (T : W → Prop)
    (hP : ∀ x, P x → T (f x))
    (hE : ∀ x y, E x y → F (f x) (f y)) : Reach F T (f a) (f b) := by
  induction h with
  | refl h => exact .refl (hP _ h)
  | tail _ he hp ih => exact .tail ih (hE _ _ he) (hP _ hp)

theorem Reach.reverse (h : Reach E P a b) (hE : Symmetry E) : Reach E P b a := by
  induction h with
  | refl h => exact .refl h
  | @tail y z h he hp ih =>
      exact (Reach.edge hp (hE he) h.finish).trans ih

theorem quartet_flip_first (hE : Symmetry E) (a b c d : V) :
    Quartet E a b c d ↔ Quartet E b a c d := by
  constructor <;> rintro ⟨P, h, h'⟩
  · exact ⟨P, h.reverse hE, h'⟩
  · exact ⟨P, h.reverse hE, h'⟩

theorem quartet_flip_second (hE : Symmetry E) (a b c d : V) :
    Quartet E a b c d ↔ Quartet E a b d c := by
  constructor <;> rintro ⟨P, h, h'⟩
  · exact ⟨P, h, h'.reverse hE⟩
  · exact ⟨P, h, h'.reverse hE⟩

theorem quartet_swap_pairs (E : Graph V) (a b c d : V) :
    Quartet E a b c d ↔ Quartet E c d a b := by
  classical
  constructor <;> rintro ⟨P, h, h'⟩
  · exact ⟨fun x => ¬ P x, h', h.mono (by intro x hx; exact not_not_intro hx)⟩
  · exact ⟨fun x => ¬ P x, h', h.mono (by intro x hx; exact not_not_intro hx)⟩

theorem quartet_rename (E : Graph V) (F : Graph W) (e : V ≃ W)
    (hE : ∀ x y, E x y ↔ F (e x) (e y)) (a b c d : V) :
    Quartet E a b c d ↔ Quartet F (e a) (e b) (e c) (e d) := by
  classical
  constructor
  · rintro ⟨P, h, h'⟩
    refine ⟨fun y => P (e.symm y), ?_, ?_⟩
    · exact h.map e _ (by intro x hx; simpa using hx) (by intro x y h; exact (hE x y).mp h)
    · exact h'.map e _ (by intro x hx; simpa using hx) (by intro x y h; exact (hE x y).mp h)
  · rintro ⟨P, h, h'⟩
    refine ⟨fun x => P (e x), ?_, ?_⟩
    · have hmap := h.map e.symm (fun x => P (e x))
        (by intro y hy; simpa using hy)
        (by intro x y hxy; exact (hE (e.symm x) (e.symm y)).mpr (by simpa using hxy))
      simpa using hmap
    · have hmap := h'.map e.symm (fun x => ¬ P (e x))
        (by intro y hy; simpa using hy)
        (by intro x y hxy; exact (hE (e.symm x) (e.symm y)).mpr (by simpa using hxy))
      simpa using hmap

end QuartetOracle
