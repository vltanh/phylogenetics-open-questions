module

public import RootedEdgeSupport.Defs

@[expose] public section

noncomputable section

namespace RootedEdgeSupport

universe u v w


variable {A : Type u} [DecidableEq A] {L M T : List (Finset A)}

lemma in_ring (ne : L ≠ []) :
    T ∈ (Finset.range L.length).image (L.rotate ·) ↔ List.IsRotated L T := by
  constructor
  · intro h
    obtain ⟨n,_,e⟩ := Finset.mem_image.mp h
    exact ⟨n,e⟩
  · rintro ⟨n,rfl⟩
    exact Finset.mem_image.mpr ⟨n % L.length,
      Finset.mem_range.mpr (Nat.mod_lt n (List.length_pos_of_ne_nil ne)),List.rotate_mod L n⟩

lemma in_orbit (ne : L ≠ []) :
    T ∈ cycleOrbit L ↔ List.IsRotated L T ∨ List.IsRotated L.reverse T := by
  have h : L.reverse ≠ [] := by simpa using ne
  unfold cycleOrbit
  rw [Finset.mem_union,in_ring ne,← List.length_reverse (as := L),in_ring h]

lemma self_orbit (ne : L ≠ []) : L ∈ cycleOrbit L :=
  (in_orbit ne).mpr (Or.inl (List.IsRotated.refl _))

lemma orbit_rotated (ne : L ≠ []) (h : List.IsRotated L M) :
    cycleOrbit L = cycleOrbit M := by
  have n : M ≠ [] := by
    have := h.perm.length_eq
    have := List.length_pos_of_ne_nil ne
    exact fun e => by subst M;simp_all
  ext T
  rw [in_orbit ne, in_orbit n]
  exact or_congr ⟨h.symm.trans,h.trans⟩ ⟨h.reverse.symm.trans,h.reverse.trans⟩

theorem cycle_key_symmetry {A : Type u} [DecidableEq A] (blocks : List (Finset A))
    (nonempty : blocks ≠ []) (hybrid : Option (Finset A)) (ends : Finset (Finset A))
    (i : ℕ) :
    cycleKey (blocks.rotate i) hybrid ends = cycleKey blocks hybrid ends ∧
      cycleKey blocks.reverse hybrid ends = cycleKey blocks hybrid ends := by
  have rot := orbit_rotated nonempty (M := blocks.rotate i) ⟨i,rfl⟩
  have flip : cycleOrbit blocks.reverse = cycleOrbit blocks := by
    simp only [cycleOrbit,List.length_reverse,List.reverse_reverse,Finset.union_comm]
  unfold cycleKey
  rw [← rot,flip]
  exact ⟨rfl,rfl⟩

theorem orbit_criterion {A : Type u} [DecidableEq A] (L M : List (Finset A))
    (ne : L ≠ []) (nm : M ≠ []) :
    cycleOrbit L = cycleOrbit M ↔ List.IsRotated L M ∨ List.IsRotated L.reverse M := by
  constructor
  · intro h
    apply (in_orbit ne).mp
    rw [h]
    exact self_orbit nm
  · rintro (h|h)
    · exact orbit_rotated ne h
    · have e := orbit_rotated (by simpa using ne : L.reverse ≠ []) h
      rw [← e]
      simp only [cycleOrbit,List.length_reverse,List.reverse_reverse,Finset.union_comm]

lemma orbit_members (ne : L ≠ []) (nm : M ≠ [])
    (h : cycleOrbit L = cycleOrbit M) : L.toFinset = M.toFinset := by
  ext x
  rw [List.mem_toFinset,List.mem_toFinset]
  rcases (orbit_criterion L M ne nm).mp h with e|e
  · exact e.mem_iff
  · simpa using (e.mem_iff (a := x))

theorem placement_keys_injective {V : Type u} {A : Type v} [DecidableEq A]
    (ring : V → List (Finset A)) (hybrid : V → Option (Finset A))
    (distinctBlobs : Function.Injective (fun v => (ring v).toFinset))
    (nonempty : ∀ v, ring v ≠ []) :
    Function.Injective (placementKey ring hybrid) := by
  intro a b hab
  cases a <;> cases b <;> simp only [placementKey,cycleKey] at hab
  · exact congrArg Placement.bridge (EdgeKey.bridge.inj hab)
  · cases hab
  · cases hab
  · next u x v y =>
      obtain ⟨o,_,e⟩ := EdgeKey.cycle.inj hab
      have eq := distinctBlobs (orbit_members (nonempty u) (nonempty v) o)
      rw [eq,e]

end RootedEdgeSupport
