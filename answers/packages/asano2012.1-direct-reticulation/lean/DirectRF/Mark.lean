module
public import DirectRF.Forest
@[expose] public noncomputable section
namespace DirectRF
open Finset

theorem marks {L : Type} (x y : L → ℕ) (i j : ℕ) (f : L → Bool)
    (c : ℕ → Bool) (r : ℕ → L) (test : L → Prop)
    (e t : ℕ ⊕ ℕ → ℕ ⊕ ℕ → Prop)
    (graph : ∀ z, e (.inl (x z)) (.inr (y z)))
    (chosen : ∀ a b, t a b → ∃ z, test z ∧
      ((a = .inl (x z) ∧ b = .inr (y z)) ∨ (b = .inl (x z) ∧ a = .inr (y z))))
    (passes : Passes 2 e t)
    (uniform : ∀ z, x z ≠ i → f z = c (x z))
    (quiet : ∀ z, test z ∨ x z = i → y z ≠ j → f z = f (r (y z)))
    (k : ℕ) (bad : Diff y r f k) : k = j := by
  let s : Finset (ℕ ⊕ ℕ) := {.inl i, .inr j}
  let color : ℕ ⊕ ℕ → Bool := Sum.elim c (f ∘ r)
  have good : ∀ z, test z → Sum.inl (x z) ∉ s → Sum.inr (y z) ∉ s →
      color (.inl (x z)) = color (.inr (y z)) := by
    intro z hz hx hy
    simp [s] at hx hy
    exact (uniform z hx).symm.trans (quiet z (.inl hz) hy)
  have flat : Flat t s color := by
    intro a b h
    obtain ⟨z, hz, (⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩ := chosen a b h
    · exact good z hz
    · exact fun hb ha => (good z hz ha hb).symm
  obtain ⟨z, rfl, ne⟩ := bad
  by_contra h
  apply ne
  by_cases hx : x z = i
  · exact quiet z (.inr hx) h
  exact (uniform z hx).trans (certificate passes s color (by simp [s]) flat _ _
    (graph z) (by simp [s, hx]) (by simp [s, h]))

theorem marked {L : Type} (y : L → ℕ) (r : ℕ → L) (f : L → Bool)
    (z : L) (h : f z ≠ f (r (y z))) : Diff y r f (y z) := by
  exact ⟨z, rfl, h⟩

theorem unique {L : Type} (x : L → ℕ) (r : ℕ → L) (f : L → Bool)
    (i j : ℕ) (a : Split x r f i) (b : Split x r f j) : i = j := by
  by_cases h : i = 0
  · by_contra ne
    have : j ≠ 0 := fun hj => ne (h.trans hj.symm)
    exact ((a j).mp ((b j).mpr ⟨rfl, this⟩)).2 h
  exact ((b i).mp ((a i).mpr ⟨rfl, h⟩)).1

theorem away {L : Type} (x : L → ℕ) (r : ℕ → L) (f g : L → Bool)
    (i : ℕ) (a : Split x r f i) (b : Split x r g i) (eq : f ∘ r = g ∘ r)
    (z : L) (ne : x z ≠ i) : f z = g z := by
  have left : f z = f (r (x z)) := by
    by_contra h
    exact ne ((a _).mp (marked x r f z h)).1
  have right : g z = g (r (x z)) := by
    by_contra h
    exact ne ((b _).mp (marked x r g z h)).1
  exact left.trans ((congrFun eq (x z)).trans right.symm)

end DirectRF
