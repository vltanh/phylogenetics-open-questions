module

public import BlobIsomorphism.CoreDefs
public import BlobIsomorphism.Align

set_option autoImplicit false

@[expose] public section

namespace BlobIsomorphismProof

open BlobIsomorphism

variable {V W C : Type} {G : Table V C} {H : Table W C} {p : C → Prop}

/-- Distinct ports and labelled taxa give unique locked vertices in each blob. -/
theorem marked_locked {V : Type} [Finite V] {G : Network V} {a : V}
    (hg : Proper G a) (i : Set Key) : Locked (blob G a i) marked := by
  intro u v hp he
  apply Subtype.ext
  change (G.label u.val, pins G a u.val) = (G.label v.val, pins G a v.val) at he
  obtain ⟨he₁, he₂⟩ := Prod.mk.inj he
  rcases hp with hp | ⟨k, hk⟩
  · change G.label u.val ≠ none at hp
    obtain ⟨k, hu⟩ := Option.ne_none_iff_exists'.mp hp
    exact hg.unique _ _ k hu (he₁.symm.trans hu)
  · change k ∈ pins G a u.val at hk
    exact same_pin hg hk (he₂ ▸ hk)

lemma fixed_part (e : Iso G H) (p : C → Prop) : frame G p = frame H p := by
  ext t
  constructor
  · rintro ⟨u, v, hu, hv, rfl⟩
    refine ⟨e.val u, e.val v, ?_, ?_, ?_⟩
    · rwa [← e.property.1]
    · rwa [← e.property.1]
    · rw [e.property.1, e.property.1 v, e.property.2]
  · rintro ⟨u, v, hu, hv, rfl⟩
    obtain ⟨u, rfl⟩ := e.val.surjective u
    obtain ⟨v, rfl⟩ := e.val.surjective v
    exact ⟨u, v, by rwa [e.property.1], by rwa [e.property.1],
      by rw [e.property.1, e.property.1 v, e.property.2]⟩

lemma fixed_boundary (e : Iso G H) (p : C → Prop) (u : V) :
    boundary G p u = boundary H p (e.val u) := by
  ext t
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨e.val v, by rwa [← e.property.1], by rw [e.property.1, e.property.2, e.property.2 v]⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨v, rfl⟩ := e.val.surjective v
    exact ⟨v, by rwa [e.property.1], by rw [e.property.1, e.property.2, e.property.2 v]⟩

def project (p : C → Prop) (e : Iso G H) : CoreMatch G H p :=
  ⟨⟨e.val.subtypeEquiv (fun x => by rw [e.property.1 x]),
    fun u => Prod.ext (e.property.1 u.val) (fixed_boundary e p u.val),
    fun u v => e.property.2 u.val v.val⟩, fixed_part e p⟩

private lemma project_injective (hh : Locked H p) :
    Function.Injective (project (G := G) (H := H) p) := by
  intro e f he
  apply Subtype.ext
  apply Equiv.ext
  intro x
  by_cases hx : p (G.label x)
  · exact hh _ _ (by rwa [← e.property.1]) ((e.property.1 x).symm.trans (f.property.1 x))
  · exact congrArg (fun m : CoreMatch G H p => (m.val.val ⟨x, hx⟩).val) he

private lemma locked_lookup (eq : frame G p = frame H p)
    (x : V) (hx : p (G.label x)) : ∃ y : W, G.label x = H.label y := by
  have ht : (G.label x, G.label x, G.edge x x) ∈ frame H p := by
    rw [← eq]
    exact ⟨x, x, hx, hx, rfl⟩
  obtain ⟨u, _, _, _, h⟩ := ht
  exact ⟨u, (congrArg Prod.fst h).symm⟩

private lemma frame_entry (hh : Locked H p) (eq : frame G p = frame H p)
    {x y : V} {u v : W} (hx : p (G.label x)) (hy : p (G.label y))
    (hu : G.label x = H.label u) (hv : G.label y = H.label v) :
    G.edge x y = H.edge u v := by
  have ht : (G.label x, G.label y, G.edge x y) ∈ frame H p := by
    rw [← eq]
    exact ⟨x, y, hx, hy, rfl⟩
  obtain ⟨u', v', hp, hq, he⟩ := ht
  obtain ⟨hl, hw⟩ := Prod.mk.inj he
  obtain ⟨hr, hw⟩ := Prod.mk.inj hw
  rw [← hh u' u hp (hl.trans hu), ← hh v' v hq (hr.trans hv), hw]

private lemma boundary_entry (hh : Locked H p) {x y : V} {u v : W}
    (eq : boundary G p x = boundary H p u)
    (hy : p (G.label y)) (hv : G.label y = H.label v) :
    G.edge x y = H.edge u v ∧ G.edge y x = H.edge v u := by
  have ht : (G.label y, G.edge x y, G.edge y x) ∈ boundary H p u := by
    rw [← eq]
    exact ⟨y, hy, rfl⟩
  obtain ⟨v', hp, he⟩ := ht
  obtain ⟨hl, hw⟩ := Prod.mk.inj he
  rw [← hh v' v hp (hl.trans hv)]
  exact Prod.mk.inj hw.symm

private lemma project_surjective (hg : Locked G p) (hh : Locked H p) :
    Function.Surjective (project (G := G) (H := H) p) := by
  intro e
  have hx : ∀ x : V, ∃ y : W, G.label x = H.label y ∧
      ∀ h : ¬ p (G.label x), (e.val.val ⟨x, h⟩).val = y := by
    intro x
    by_cases h : p (G.label x)
    · obtain ⟨y, hy⟩ := locked_lookup e.property x h
      exact ⟨y, hy, fun hn => (hn h).elim⟩
    · exact ⟨_, congrArg Prod.fst (e.val.property.1 ⟨x, h⟩), fun _ => rfl⟩
  choose f hl hf using hx
  have hinj : Function.Injective f := by
    intro x y he
    have hl' := (hl x).trans ((congrArg H.label he).trans (hl y).symm)
    by_cases h : p (G.label x)
    · exact hg x y h hl'
    · have hy : ¬ p (G.label y) := hl' ▸ h
      exact congrArg Subtype.val (e.val.val.injective
        (Subtype.ext ((hf x h).trans (he.trans (hf y hy).symm))))
  have hsurj : Function.Surjective f := by
    intro y
    by_cases h : p (H.label y)
    · obtain ⟨x, hx⟩ := locked_lookup e.property.symm y h
      exact ⟨x, (hh y (f x) h (hx.trans (hl x))).symm⟩
    · obtain ⟨x, he⟩ := e.val.val.surjective ⟨y, h⟩
      exact ⟨x.val, (hf x.val x.property).symm.trans (congrArg Subtype.val he)⟩
  have hb (x : V) (h : ¬ p (G.label x)) : boundary G p x = boundary H p (f x) := by
    rw [← hf x h]
    exact congrArg Prod.snd (e.val.property.1 ⟨x, h⟩)
  have hedge (x y : V) : G.edge x y = H.edge (f x) (f y) := by
    by_cases h : p (G.label x) <;> by_cases k : p (G.label y)
    · exact frame_entry hh e.property h k (hl x) (hl y)
    · exact (boundary_entry hh (hb y k) h (hl x)).2
    · exact (boundary_entry hh (hb x h) k (hl y)).1
    · rw [← hf x h, ← hf y k]
      exact e.val.property.2 ⟨x, h⟩ ⟨y, k⟩
  refine ⟨⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, hl, hedge⟩, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  apply Equiv.ext
  intro x
  exact Subtype.ext (hf x.val x.property).symm

/-- Projection gives a bijection, including the frame-consistency test. -/
theorem core_bijection {V W C : Type} {G : Table V C} {H : Table W C} {p : C → Prop}
    (hg : Locked G p) (hh : Locked H p) :
    Nonempty (Iso G H ≃ CoreMatch G H p) := by
  exact ⟨Equiv.ofBijective _ ⟨project_injective hh, project_surjective hg hh⟩⟩

/-- Exact reduction to the decorated free vertices. -/
theorem core_count {V W C : Type} {G : Table V C} {H : Table W C} {p : C → Prop}
    (hg : Locked G p) (hh : Locked H p) :
    Nat.card (Iso G H) = Nat.card (CoreMatch G H p) := by
  exact Nat.card_congr (Classical.choice (core_bijection hg hh))

/-- A target entirely covered by unique markers admits at most one vertex map. -/
theorem all_locked {V W C : Type} {G : Table V C} {H : Table W C} {p : C → Prop}
    (hh : Locked H p) (hall : ∀ v, p (H.label v)) :
    Nat.card (Iso G H) ≤ 1 := by
  have : Subsingleton (Iso G H) := by
    constructor
    intro e f
    apply Subtype.ext
    apply Equiv.ext
    intro u
    exact hh _ _ (hall _) ((e.property.1 u).symm.trans (f.property.1 u))
  let : Fintype (Iso G H) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_le_one_iff_subsingleton]
  infer_instance

end BlobIsomorphismProof
