module

public import LocalCompletions.Count

set_option autoImplicit false

@[expose] public section

open LocalCompletionsChallenge

namespace LocalCompletions

variable {R C T D : Type*}

variable [LinearOrder C] [LinearOrder D]

def MapInput (U : Partial R C) (V : Partial T D) (f : T → R) (g : D → C) : Prop :=
  ∀ r i b, V r i = some b → U (f r) (g i) = some b

theorem transfer {U : Partial R C} {V : Partial T D} {f : T → R} {g : D → C}
    (hg : Monotone g) (obs : MapInput U V f g)
    {X : Complete R C} (hc : Completes U X) (hs : SongGood X) :
    Completes V (pull X f g) ∧ SongGood (pull X f g) :=
  ⟨fun r i b hb => hc (f r) (g i) b (obs r i _ hb), pull_good hs f g hg⟩

theorem transfer_sat {U : Partial R C} {V : Partial T D} {f : T → R} {g : D → C}
    (hg : Monotone g) (obs : MapInput U V f g) (h : Satisfiable U) :
    Satisfiable V := by
  obtain ⟨X, hc, hs⟩ := h
  exact ⟨_, transfer hg obs hc hs⟩

variable [Fintype C] [Fintype D]

theorem mutual_optimal {U : Partial R C} {V : Partial T D} {f : T → R} {g : D → C}
    {a : R → T} {b : C → D}
    (hg : Monotone g) (hb : Monotone b) (obs : MapInput U V f g) (rev : MapInput V U a b)
    {X : Complete R C} (h : Optimal U X) :
    Optimal V (pull X f g) ∧ gallCount (pull X f g) = gallCount X := by
  obtain ⟨hc, hs, opt⟩ := h
  obtain ⟨c, s⟩ := transfer hg obs hc hs
  have lb (Y) (cy : Completes V Y) (sy : SongGood Y) : gallCount X ≤ gallCount Y := by
    obtain ⟨c', s'⟩ := transfer hb rev cy sy
    exact (opt _ c' s').trans (projection_bound sy a b hb).2
  have eq := le_antisymm (projection_bound hs f g hg).2 (lb _ c s)
  exact ⟨⟨c, s, fun Y cy sy => eq.le.trans (lb Y cy sy)⟩, eq⟩

omit [Fintype C] in
theorem feasible_by_row_core (U : Partial R C) (K : Finset R)
    (rep : R → {r : R // r ∈ K}) (hrep : ∀ r, RowExtension U (rep r).1 r) :
    Satisfiable U ↔ Satisfiable (rowProjection U K) := by
  have obs : MapInput (rowProjection U K) U rep id := hrep
  have rev : MapInput U (rowProjection U K) Subtype.val id := fun _ _ _ h => h
  exact ⟨transfer_sat monotone_id rev, transfer_sat monotone_id obs⟩

theorem optimum_by_row_core (U : Partial R C) (K : Finset R)
    (rep : R → {r : R // r ∈ K}) (hrep : ∀ r, RowExtension U (rep r).1 r)
    (_hfix : ∀ r : {r : R // r ∈ K}, rep r.1 = r)
    (X : Complete {r : R // r ∈ K} C) (hX : Optimal (rowProjection U K) X) :
    Optimal U (fun r i => X (rep r) i) ∧
      gallCount (fun r i => X (rep r) i) = gallCount X := by
  have obs : MapInput (rowProjection U K) U rep id := hrep
  have rev : MapInput U (rowProjection U K) Subtype.val id := fun _ _ _ h => h
  exact mutual_optimal monotone_id monotone_id obs rev hX

omit [Fintype C] in
theorem feasible_by_site_runs (U : Partial R C) (K : Finset C)
    (rep : C → {i : C // i ∈ K})
    (_hfix : ∀ i : {i : C // i ∈ K}, rep i.1 = i)
    (hmono : Monotone (fun i => (rep i).1))
    (hobs : ∀ r i, U r (rep i).1 = U r i) :
    Satisfiable U ↔ Satisfiable (siteProjection U K) := by
  have obs : MapInput (siteProjection U K) U id rep :=
    fun r i b h => (hobs r i).trans h
  have rev : MapInput U (siteProjection U K) id Subtype.val := fun _ _ _ h => h
  have mon : Monotone rep := fun _ _ h => hmono h
  exact ⟨transfer_sat (fun _ _ h => h) rev, transfer_sat mon obs⟩

theorem optimum_by_site_runs (U : Partial R C) (K : Finset C)
    (rep : C → {i : C // i ∈ K})
    (_hfix : ∀ i : {i : C // i ∈ K}, rep i.1 = i)
    (hmono : Monotone (fun i => (rep i).1))
    (hobs : ∀ r i, U r (rep i).1 = U r i)
    (X : Complete R {i : C // i ∈ K}) (hX : Optimal (siteProjection U K) X) :
    Optimal U (fun r i => X r (rep i)) ∧
      gallCount (fun r i => X r (rep i)) = gallCount X := by
  have obs : MapInput (siteProjection U K) U id rep :=
    fun r i b h => (hobs r i).trans h
  have rev : MapInput U (siteProjection U K) id Subtype.val := fun _ _ _ h => h
  have mon : Monotone rep := fun _ _ h => hmono h
  exact mutual_optimal mon (fun _ _ h => h) obs rev hX

end LocalCompletions
