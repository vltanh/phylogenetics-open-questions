module
public import RowCrossover.Rows

public section

namespace RowCrossover

private theorem mem_greatest {V : Type} [Fintype V] (S : Supports V) (t s : V) :
    s ∈ greatestTrap S t ↔ ∃ A, Trap S t A ∧ s ∈ A := by
  classical
  simp [greatestTrap]

theorem greatest_is_trap {V : Type} [Fintype V] (S : Supports V) (t : V) :
    Trap S t (greatestTrap S t) := by
  refine ⟨fun ht => ?_, fun s hs => ?_⟩
  · obtain ⟨A, hA, h⟩ := (mem_greatest S t t).mp ht
    exact hA.1 h
  · obtain ⟨A, hA, h⟩ := (mem_greatest S t s).mp hs
    obtain ⟨p, hsub⟩ := hA.2 s h
    exact ⟨p, fun u hu => (mem_greatest S t u).mpr ⟨A, hA, hsub hu⟩⟩

private inductive Route {V : Type} (edge : V → V → Prop) : V → V → List V → Prop
  | nil (s : V) : Route edge s s []
  | step {s u z : V} {sources : List V} :
      edge s u → Route edge u z sources → Route edge s z (s :: sources)

private theorem Route.suffix {V : Type} {E : V → V → Prop} {b z u : V} {l : List V}
    (h : Route E b z l) (hnd : l.Nodup) (hu : u ∈ l) :
    ∃ k, Route E u z k ∧ k.Nodup ∧ k ⊆ l := by
  induction h with
  | nil => simp at hu
  | @step s x z sources edge rest ih =>
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ⟨_, .step edge rest, hnd, fun _ h => h⟩
      · obtain ⟨k, hk, hkn, hsub⟩ := ih hnd.of_cons hu
        exact ⟨k, hk, hkn, fun v hv => List.mem_cons_of_mem _ (hsub hv)⟩

private theorem Route.transfer {V : Type} {E F : V → V → Prop} {b z : V} {l : List V}
    (h : Route E b z l) (hr : ∀ s ∈ l, ∀ u, E s u → F s u) : Route F b z l := by
  induction h with
  | nil s => exact .nil s
  | @step s u z sources edge rest ih =>
      exact .step (hr s (List.mem_cons_self ..) u edge)
        (ih fun v hv => hr v (List.mem_cons_of_mem _ hv))

private theorem Route.reach {V : Type} {E : V → V → Prop} {b z : V} {l : List V}
    (h : Route E b z l) : Relation.ReflTransGen E b z := by
  induction h with
  | nil => exact .refl
  | step edge _ ih => exact ih.head edge

private theorem route_before_entry {V : Type} {E : V → V → Prop} (A : Finset V)
    {b z : V} (h : Relation.ReflTransGen E b z) (hz : z ∈ A) :
    ∃ z' l, z' ∈ A ∧ l.Nodup ∧ (∀ v ∈ l, v ∉ A) ∧ Route E b z' l := by
  classical
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨_, [], hz, List.nodup_nil, by simp, .nil _⟩
  | @head s u edge _ ih =>
      obtain ⟨z', l, hz', hnd, hout, hp⟩ := ih
      by_cases hs : s ∈ A
      · exact ⟨s, [], hs, List.nodup_nil, by simp, .nil s⟩
      by_cases hsl : s ∈ l
      · obtain ⟨k, hk, hkn, hsub⟩ := hp.suffix hnd hsl
        exact ⟨z', k, hz', hkn, fun v hv => hout v (hsub hv), hk⟩
      · refine ⟨z', s :: l, hz', List.nodup_cons.mpr ⟨hsl, hnd⟩, ?_, .step edge hp⟩
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact hs
        · exact hout v hv

private theorem select_route_into_trap {V : Type} (S : Supports V) (t : V) (A : Finset V)
    (hA : Trap S t A) {b z : V} {l : List V} (hp : Route (unionArc S t) b z l)
    (hnd : l.Nodup) (hout : ∀ v ∈ l, v ∉ A) :
    ∃ m : V → Bool, (∀ s ∈ A, selectedSupport S m s ⊆ A) ∧
      Route (arc (selectedSupport S m) t) b z l := by
  classical
  induction hp with
  | nil v =>
      let m (s : V) : Bool := if h : s ∈ A then Classical.choose (hA.2 s h) else false
      refine ⟨m, fun s hs => ?_, .nil v⟩
      simpa [selectedSupport, m, hs] using Classical.choose_spec (hA.2 s hs)
  | @step s u z sources edge rest ih =>
      obtain ⟨m, hclosed, hr⟩ := ih hnd.of_cons (fun v hv => hout v (List.mem_cons_of_mem _ hv))
      have src : s ≠ t := edge.elim And.left And.left
      have he : ∃ p, u ∈ S p s := edge.elim (fun h => ⟨false, h.2⟩) (fun h => ⟨true, h.2⟩)
      obtain ⟨p, hp⟩ := he
      let m' := Function.update m s p
      refine ⟨m', fun v hv => ?_, .step ⟨src, ?_⟩ (hr.transfer ?_)⟩
      · have hne : v ≠ s := fun h => hout s (List.mem_cons_self ..) (h ▸ hv)
        simpa [m', selectedSupport, Function.update_of_ne hne] using hclosed v hv
      · simpa [m', selectedSupport] using hp
      · intro v hv w hedge
        have hne : v ≠ s := fun h => (List.nodup_cons.mp hnd).1 (h ▸ hv)
        simpa [arc, m', selectedSupport, Function.update_of_ne hne] using hedge

private theorem closed_reach {V : Type} (S : V → Finset V) (t : V) (A : Finset V)
    (hclosed : ∀ s ∈ A, S s ⊆ A) {x y : V} (h : Relation.ReflTransGen (arc S t) x y)
    (hx : x ∈ A) : y ∈ A := by
  induction h with
  | refl => exact hx
  | tail _ hedge ih => exact hclosed _ ih hedge.2

/-- A union route to the greatest trap yields a fixed bad mask and a reachable trapped state. -/
theorem reachable_trap_has_counterexample {V : Type} [Fintype V]
    (S : Supports V) (t b s : V) (hs : s ∈ greatestTrap S t)
    (h : Relation.ReflTransGen (unionArc S t) b s) :
    ∃ (m : V → Bool) (z : V), z ∈ greatestTrap S t ∧
      Relation.ReflTransGen (arc (selectedSupport S m) t) b z ∧
      ¬ Relation.ReflTransGen (arc (selectedSupport S m) t) z t := by
  let A := greatestTrap S t
  have hA : Trap S t A := greatest_is_trap S t
  obtain ⟨z, l, hz, hnd, hout, hr⟩ := route_before_entry A h hs
  obtain ⟨m, hm, hp⟩ := select_route_into_trap S t A hA hr hnd hout
  exact ⟨m, z, hz, hp.reach, fun ht => hA.1 (closed_reach _ _ _ hm ht hz)⟩

/-- Every fixed row mask has the terminal path property exactly when the union graph avoids the greatest trap. -/
theorem all_masks_end_iff_no_reachable_trap {V : Type} [Fintype V]
    (S : Supports V) (t b : V) (_hrows : ∀ p s, s ≠ t → (S p s).Nonempty) :
    (∀ m, EndsFrom (selectedSupport S m) t b) ↔
      ∀ s ∈ greatestTrap S t, ¬ Relation.ReflTransGen (unionArc S t) b s := by
  classical
  constructor
  · intro h s hs hreach
    obtain ⟨m, z, _, hreach', hbad⟩ := reachable_trap_has_counterexample S t b s hs hreach
    exact hbad (h m z hreach')
  · intro h m s hreach
    by_contra hbad
    let A := Finset.univ.filter (fun u => ¬ Relation.ReflTransGen (arc (selectedSupport S m) t) u t)
    have hA : Trap S t A := by
      refine ⟨fun hmem => (Finset.mem_filter.mp hmem).2 .refl, fun u hu => ⟨m u, fun v hv => ?_⟩⟩
      have hu' := (Finset.mem_filter.mp hu).2
      have hne : u ≠ t := fun eq => hu' (eq ▸ .refl)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, fun ht => hu' (ht.head ⟨hne, hv⟩)⟩
    have hs : s ∈ greatestTrap S t :=
      (mem_greatest S t s).mpr ⟨A, hA, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hbad⟩⟩
    have inc {u v : V} (he : arc (selectedSupport S m) t u v) : unionArc S t u v := by
      cases hmu : m u
      · exact Or.inl ⟨he.1, by simpa [selectedSupport, hmu] using he.2⟩
      · exact Or.inr ⟨he.1, by simpa [selectedSupport, hmu] using he.2⟩
    exact h s hs (Relation.ReflTransGen.mono (fun _ _ he => inc he) _ _ hreach)

/-- A deletion step cannot remove a member of any trap inside the candidate set. -/
theorem deletion_preserves_traps {V : Type} [DecidableEq V] (S : Supports V)
    (t s : V) (A B : Finset V) (htrap : Trap S t B) (hsub : B ⊆ A)
    (hesc : BothEscape S A s) : B ⊆ A.erase s := by
  intro u hu
  refine Finset.mem_erase.mpr ⟨?_, hsub hu⟩
  rintro rfl
  obtain ⟨p, hp⟩ := htrap.2 u hu
  obtain ⟨v, hv, hnot⟩ := hesc p
  exact hnot (hsub (hp hv))

/-- A stable candidate containing all traps is the greatest trap. -/
theorem stable_deletion_is_greatest {V : Type} [Fintype V] (S : Supports V)
    (t : V) (A : Finset V) (ht : t ∉ A)
    (hinv : ∀ B, Trap S t B → B ⊆ A)
    (hstop : ∀ s ∈ A, ¬ BothEscape S A s) : A = greatestTrap S t := by
  classical
  have hA : Trap S t A := ⟨ht, fun s hs => by
    have h := hstop s hs
    unfold BothEscape at h
    push Not at h
    obtain ⟨p, hp⟩ := h
    exact ⟨p, fun u hu => hp u hu⟩⟩
  exact Finset.Subset.antisymm
    (fun s hs => (mem_greatest S t s).mpr ⟨A, hA, hs⟩)
    (hinv _ (greatest_is_trap S t))

end RowCrossover
