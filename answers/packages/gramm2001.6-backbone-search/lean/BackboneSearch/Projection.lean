module
public import BackboneSearch.Minima

@[expose] public section
namespace BackboneSearch

def Fresh (T : BTree) (xs : List Nat) : Prop :=
  xs.Nodup ∧ ∀ x ∈ xs, x ∉ anchorSet T

def remaining (c : Costs) (B : BTree) (xs : List Nat) : Nat :=
  (xs.map (fun x => listMin ((sites B).map (placementCost c B x)))).sum

theorem proper_fresh (B : BTree) (xs : List Nat) (valid : proper B xs) : Fresh B xs := by
  rcases List.nodup_cons.mp valid.1 with ⟨h0, hnd⟩
  rcases List.nodup_append.mp hnd with ⟨hB, hxs, disj⟩
  refine ⟨hxs, ?_⟩
  intro x hx hmem
  simp only [anchorSet, Finset.mem_insert, List.mem_toFinset] at hmem
  rcases hmem with rfl | hmem
  · exact h0 (List.mem_append.mpr (Or.inr hx))
  · exact disj x hmem x hx rfl

theorem Fresh.tail_insert {T : BTree} {x : Nat} {xs : List Nat}
    (fresh : Fresh T (x::xs)) (p : List Bool) (hp : p ∈ sites T) :
    Fresh (insertAt T p x) xs := by
  rcases List.nodup_cons.mp fresh.1 with ⟨hx, hxs⟩
  refine ⟨hxs, ?_⟩
  intro y hy
  rw [anchorSet_insert T p x hp]
  simp only [Finset.mem_insert, not_or]
  refine ⟨?_, fresh.2 y (List.mem_cons_of_mem x hy)⟩
  intro heq
  subst y
  exact hx hy

/-- Exact lower bound and an attaining literal extension, with the region invariant constructed. -/
theorem state_projection (c : Costs) (B T : BTree)
    (origin : List Bool → List Bool) (seen : List Bool → Nat)
    (inv : RegionInv B T origin seen) (xs : List Nat) (fresh : Fresh T xs) :
    (∀ U ∈ grow T xs, retained B T c + remaining c B xs ≤ retained B U c) ∧
    ∃ U ∈ grow T xs, retained B U c = retained B T c + remaining c B xs := by
  induction xs generalizing T origin seen with
  | nil =>
    constructor
    · intro U hU
      have h : U = T := by simpa [grow] using hU
      subst U
      simp [remaining]
    · exact ⟨T, by simp [grow], by simp [remaining]⟩
  | cons x xs ih =>
    have hx : x ∉ anchorSet T := fresh.2 x (by simp)
    have child (p : List Bool) (hp : p ∈ sites T) :=
      ih (insertAt T p x) (fun q => origin (originSite T p q))
        (Function.update seen (origin p) (seen (origin p)+1))
        (regionInv_step B T origin seen inv x hx p hp) (fresh.tail_insert p hp)
    constructor
    · intro U hU
      rcases List.mem_flatMap.mp hU with ⟨p, hp, hU⟩
      have h := (child p hp).1 U hU
      have hm := placement_min_le c B x (origin p) (inv.2.1 p hp)
      rw [retained_increment c B T origin seen inv x hx p hp] at h
      simp only [remaining, List.map_cons, List.sum_cons] at *
      omega
    · obtain ⟨e, he, hmin⟩ := placement_min_attained c B x
      obtain ⟨p, hp, hpe⟩ := inv.surjective e he
      obtain ⟨U, hU, hcost⟩ := (child p hp).2
      refine ⟨U, List.mem_flatMap.mpr ⟨p,hp,hU⟩, ?_⟩
      rw [retained_increment c B T origin seen inv x hx p hp, hpe, hmin] at hcost
      simpa only [remaining, List.map_cons, List.sum_cons, Nat.add_assoc] using hcost

theorem projection_exact (c : Costs) (B : BTree) (xs : List Nat) (valid : proper B xs) :
    (∀ T ∈ grow B xs, bound c B xs ≤ retained B T c) ∧
    ∃ T ∈ grow B xs, retained B T c = bound c B xs := by
  have h := state_projection c B B id (fun _ => 0) (regionInv_initial B) xs (proper_fresh B xs valid)
  simpa only [retained_self, remaining, bound] using h

theorem projection_monotone (c : Costs) (B : BTree) (x : Nat) (xs : List Nat)
    (valid : proper B (x::xs)) (p : List Bool) (hp : p ∈ sites B) :
    bound c B (x::xs) ≤ bound c (insertAt B p x) xs := by
  have fresh := (proper_fresh B (x::xs) valid).tail_insert p hp
  obtain ⟨T, hT, hcost⟩ := (state_projection c (insertAt B p x) (insertAt B p x)
    id (fun _ => 0) (regionInv_initial _) xs fresh).2
  have parent : T ∈ grow B (x::xs) := List.mem_flatMap.mpr ⟨p,hp,hT⟩
  have lower := (projection_exact c B (x::xs) valid).1 T parent
  have sub : anchorSet B ⊆ anchorSet (insertAt B p x) := by
    rw [anchorSet_insert B p x hp]
    exact Finset.subset_insert x _
  have more := retained_mono c B (insertAt B p x) T sub
  rw [retained_self] at hcost
  calc
    bound c B (x::xs) ≤ retained (insertAt B p x) T c := lower.trans more
    _ = bound c (insertAt B p x) xs := by simpa only [bound, remaining] using hcost

end BackboneSearch
