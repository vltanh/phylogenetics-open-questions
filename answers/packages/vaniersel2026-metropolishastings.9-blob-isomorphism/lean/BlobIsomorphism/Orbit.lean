module

public import BlobIsomorphism.Size
public import BlobIsomorphism.StabilizerDefs

set_option autoImplicit false

@[expose] public section

namespace BlobIsomorphismProof

open BlobIsomorphism

variable {V W C : Type} {G : Table V C} {H : Table W C} {U : Set V} {x u : V}

def composeIso {X : Type} {K : Table X C} (e : Iso G H) (f : Iso H K) : Iso G K :=
  ⟨e.val.trans f.val, fun x => (e.property.1 x).trans (f.property.1 _),
    fun x y => (e.property.2 x y).trans (f.property.2 _ _)⟩

def idStab (G : Table V C) (U : Set V) : Stabilizer G U :=
  ⟨⟨Equiv.refl _, fun _ => rfl, fun _ _ => rfl⟩, fun _ _ => rfl⟩

private lemma orbit_seed (G : Table V C) (U : Set V) (u : V) : u ∈ orbit G U u :=
  ⟨idStab G U, rfl⟩

private lemma image_fresh (hx : x ∉ U) (hu : u ∈ fresh G U x)
    (e : Stabilizer G U) : e.val.val u ∈ fresh G U x := by
  constructor
  · by_contra hn
    have hh := e.property _ hn
    exact hn (e.val.val.injective hh.symm ▸ hu.1)
  · have hh := map_adj e.val hu.2
    rwa [e.property x hx] at hh

private lemma orbit_sub (hx : x ∉ U) (hu : u ∈ fresh G U x) :
    orbit G U u ⊆ fresh G U x := by
  rintro _ ⟨e, rfl⟩
  exact image_fresh hx hu e

private lemma determines [Finite V] (hx : x ∉ U) (hu : u ∈ fresh G U x)
    (hc : (fresh G U x).ncard ≤ 2) (e f : Stabilizer G U) (he : e.val.val u = f.val.val u)
    {v : V} (hv : v ∈ fresh G U x) : e.val.val v = f.val.val v := by
  by_cases h : v = u
  · exact h ▸ he
  let S := fresh G U x \ {f.val.val u}
  have hm := image_fresh hx hu f
  have he' : S.ncard ≤ 1 := by
    have ht := Set.ncard_sdiff_add_ncard_of_subset
      (Set.singleton_subset_iff.mpr hm)
    rw [Set.ncard_singleton] at ht
    unfold S
    omega
  apply (Set.ncard_le_one (Set.toFinite S)).mp he'
  · exact ⟨image_fresh hx hv e, fun hh => h (e.val.val.injective (Eq.trans hh he.symm))⟩
  · exact ⟨image_fresh hx hv f, fun hh => h (f.val.val.injective hh)⟩

/-- One image query accounts for every undiscovered neighbour of the pivot. -/
theorem orbit_step {V C : Type} [Finite V] {G : Table V C} {U : Set V} {x u : V}
    (hx : x ∉ U) (hu : u ∈ fresh G U x) (hc : (fresh G U x).ncard ≤ 2) :
    Nat.card (Stabilizer G U) =
      (orbit G U u).ncard * Nat.card (Stabilizer G (U \ fresh G U x)) := by
  have hr : ∀ y : orbit G U u, ∃ e : Stabilizer G U, e.val.val u = y.val :=
    fun y => y.property
  choose r hr using hr
  let f : orbit G U u × Stabilizer G (U \ fresh G U x) → Stabilizer G U :=
    fun t => ⟨composeIso t.2.val (r t.1).val, fun v hv => by
      change (r _).val.val (t.2.val.val v) = v
      rw [t.2.property v (fun h => hv h.1), (r _).property v hv]⟩
  have hf (y : orbit G U u) (e : Stabilizer G (U \ fresh G U x)) :
      (f (y, e)).val.val u = y.val := by
    change (r y).val.val (e.val.val u) = y.val
    rw [e.property u (fun h => h.2 hu), hr]
  have hinj : Function.Injective f := by
    rintro ⟨y, e⟩ ⟨z, g⟩ h
    have hy : y = z := Subtype.ext ((hf y e).symm.trans
      ((congrArg (fun i : Stabilizer G U => i.val.val u) h).trans (hf z g)))
    subst z
    refine Prod.ext rfl ?_
    apply Subtype.ext
    apply Subtype.ext
    apply Equiv.ext
    intro v
    exact (r y).val.val.injective (congrArg (fun i : Stabilizer G U => i.val.val v) h)
  have hsurj : Function.Surjective f := by
    intro e
    let y : orbit G U u := ⟨e.val.val u, e, rfl⟩
    let g := composeIso e.val (invIso (r y).val)
    have hg (v : V) (hv : v ∉ U \ fresh G U x) : g.val v = v := by
      have he : e.val.val v = (r y).val.val v := by
        by_cases h : v ∈ U
        · exact determines hx hu hc e (r y) (hr y).symm (by_contra fun hn => hv ⟨h, hn⟩)
        · exact (e.property v h).trans ((r y).property v h).symm
      exact (r y).val.val.symm_apply_eq.mpr he
    refine ⟨(y, ⟨g, hg⟩), ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    apply Equiv.ext
    intro v
    exact (r y).val.val.apply_symm_apply _
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)).symm.trans (Nat.card_prod _ _)

private lemma fork_exists [Finite V] {p : C → Prop}
    (ht : Trivalent G) (hc : Connected G) (hs : Seed G p)
    (hsub : U ⊆ unmarked G p) (hu : U.Nonempty) :
    ∃ x ∉ U, (fresh G U x).Nonempty ∧ (fresh G U x).ncard ≤ 2 := by
  obtain ⟨a, ha, ha'⟩ := hs
  let X : Set V := {x | x ∉ U ∧ (x = a ∨ ∃ y ∉ U, x ≠ y ∧ Adj G x y)}
  have hX : a ∈ X := ⟨fun h => hsub h ha, Or.inl rfl⟩
  obtain ⟨w, hw⟩ := hu
  obtain ⟨x, hx, z, hz, e⟩ := hc X ⟨a, hX⟩ ⟨w, fun h => h.1 hw⟩
  have hxz : x ≠ z := fun he => hz (he ▸ hx)
  have hz' : z ∈ U := by
    by_contra h
    exact hz ⟨h, Or.inr ⟨x, hx.1, hxz.symm, adj_swap e⟩⟩
  refine ⟨x, hx.1, ⟨z, hz', e⟩, ?_⟩
  let N : Set V := {y | x ≠ y ∧ Adj G x y}
  have hN : fresh G U x ⊆ N :=
    fun v hv => ⟨fun he => hx.1 (he.symm ▸ hv.1), hv.2⟩
  rcases hx.2 with rfl | ⟨y, hy, hn, hv⟩
  · exact le_trans (Set.ncard_le_ncard hN) ha'
  · have he : fresh G U x ⊂ N :=
      ⟨hN, fun h => hy (h (show y ∈ N from ⟨hn, hv⟩)).1⟩
    exact Nat.le_of_lt_succ (lt_of_lt_of_le (Set.ncard_lt_ncard he) (ht x))

private lemma stabilize_power [Finite V] {p : C → Prop}
    (ht : Trivalent G) (hc : Connected G) (hs : Seed G p)
    (U : Set V) (hsub : U ⊆ unmarked G p) :
    ∃ d : ℕ, 2 * d ≤ U.ncard ∧ Nat.card (Stabilizer G U) = 2 ^ d := by
  by_cases hu : U.Nonempty
  · obtain ⟨x, hx, ⟨u, h⟩, hf⟩ := fork_exists ht hc hs hsub hu
    have hs' : fresh G U x ⊆ U := fun _ h => h.1
    have hsize := Set.ncard_sdiff_add_ncard_of_subset hs'
    have horb := Set.ncard_le_ncard (orbit_sub hx h)
    have hpos : 0 < (orbit G U u).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨_, orbit_seed G U u⟩
    have hlt : (U \ fresh G U x).ncard < U.ncard := by omega
    obtain ⟨d, hd, he⟩ := stabilize_power ht hc hs (U \ fresh G U x) (fun _ hv => hsub hv.1)
    rw [orbit_step hx h hf, he]
    by_cases h₁ : (orbit G U u).ncard = 1
    · exact ⟨d, by omega, by rw [h₁, one_mul]⟩
    · have h₂ : (orbit G U u).ncard = 2 := by omega
      exact ⟨d + 1, by omega, by rw [h₂, pow_succ, Nat.mul_comm]⟩
  · have : Subsingleton (Stabilizer G U) := by
      constructor
      intro e f
      apply Subtype.ext
      apply Subtype.ext
      apply Equiv.ext
      intro x
      have hx : x ∉ U := fun h => hu ⟨_, h⟩
      exact (e.property x hx).trans (f.property x hx).symm
    have hne : Nonempty (Stabilizer G U) := ⟨idStab _ _⟩
    exact ⟨0, by omega, Nat.card_unique⟩
termination_by U.ncard

/-- A connected trivalent table with a locked seed has exact power-of-two symmetry. -/
theorem symmetry_power {V C : Type} [Finite V] {G : Table V C} {p : C → Prop}
    (ht : Trivalent G) (hc : Connected G) (hs : Seed G p) (hl : Locked G p) :
    ∃ d : ℕ, 2 * d ≤ Nat.card (Free G p) ∧ Nat.card (Iso G G) = 2 ^ d := by
  let e : Iso G G ≃ Stabilizer G (unmarked G p) := {
    toFun f := ⟨f, fun x hx => (hl x (f.val x) (not_not.mp hx) (f.property.1 x)).symm⟩
    invFun f := f.val
    left_inv _ := rfl
    right_inv _ := rfl
  }
  rw [Nat.card_congr e]
  exact stabilize_power ht hc hs (unmarked G p) (Set.Subset.refl _)

/-- Nonempty comparison fibres have the automorphism count of either input. -/
theorem fibre_count {V W C : Type} {G : Table V C} {H : Table W C} (e : Iso G H) :
    Nat.card (Iso G H) = Nat.card (Iso G G) := by
  let φ : Iso G H ≃ Iso G G := {
    toFun f := composeIso f (invIso e)
    invFun f := composeIso f e
    left_inv f := Subtype.ext (Equiv.ext (fun _ => e.val.apply_symm_apply _))
    right_inv f := Subtype.ext (Equiv.ext (fun _ => e.val.symm_apply_apply _))
  }
  exact Nat.card_congr φ

end BlobIsomorphismProof
