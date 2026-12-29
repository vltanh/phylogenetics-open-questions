module

public import LocalCompletions.Encode

set_option autoImplicit false

@[expose] public section

open LocalCompletionsChallenge

namespace LocalCompletions

variable {R C T D : Type*}

theorem fill_ok (U : Partial R C) (a : Hole U → Bool) : Completes U (fill U a) := by
  intro r i b hb
  simp [fill,hb]

theorem fill_unique (U : Partial R C) (X : Complete R C) :
    Completes U X ↔ ∃! a, X = fill U a := by
  constructor
  · intro h
    refine ⟨fun p => X p.1.1 p.1.2, ?_, ?_⟩
    · funext r i
      cases e : U r i with
      | none => simp [fill,e]
      | some b => simpa [fill,e] using (h r i b e).symm
    · intro a eq
      subst X
      funext p
      simp [fill, p.2]
  · rintro ⟨a,rfl,_⟩
    exact fill_ok U a

theorem search_size [DecidableEq R] [DecidableEq C] [Fintype R] [Fintype C] (U : Partial R C) :
    Fintype.card (Hole U → Bool) = 2 ^ Fintype.card (Hole U) := by
  simp

variable [LinearOrder C] [Fintype C]

theorem optimal_fill (U : Partial R C) {X : Complete R C} (ho : Optimal U X) :
    ∃ a, X = fill U a := ((fill_unique U X).mp ho.1).exists

theorem best_fill (U : Partial R C) :
    Satisfiable U ↔ ∃ a, Optimal U (fill U a) := by
  constructor
  · rintro ⟨Y,cy,sy⟩
    let P (n : ℕ) := ∃ a, SongGood (fill U a) ∧ gallCount (fill U a) = n
    have ex : ∃ n, P n := by
      obtain ⟨a,rfl,_⟩ := (fill_unique _ _).mp cy
      exact ⟨_, a, sy, rfl⟩
    classical
    obtain ⟨a, hs, eq⟩ := Nat.find_spec ex
    refine ⟨a, fill_ok U a, hs, fun Z cz sz => ?_⟩
    obtain ⟨b,rfl,_⟩ := (fill_unique _ _).mp cz
    exact eq.le.trans (Nat.find_min' ex ⟨b,sz,rfl⟩)
  · rintro ⟨a,ca,sa,_⟩
    exact ⟨_,ca,sa⟩

theorem dominated_runs (U : Partial R C) (K : Finset C)
    (g : C → {i : C // i ∈ K}) (hg : Monotone g)
    (obs : ∀ r i b, U r i = some b → U r (g i).val = some b) :
    (Satisfiable U ↔ Satisfiable (siteProjection U K)) ∧
    ∀ X, Optimal (siteProjection U K) X →
      Optimal U (fun r i => X r (g i)) ∧ gallCount (fun r i => X r (g i)) = gallCount X := by
  have f : MapInput (siteProjection U K) U id g := obs
  have b : MapInput U (siteProjection U K) id Subtype.val := fun _ _ _ h => h
  exact ⟨⟨transfer_sat (fun _ _ h => h) b, transfer_sat hg f⟩,
    fun _ h => mutual_optimal hg (fun _ _ h => h) f b h⟩

end LocalCompletions
