module
public import BridgePaths
public import Mathlib
@[expose] public section

namespace LevelTwo
open NetworkDistances

variable {V W V' W' X : Type*}

def SameSide : V ⊕ W → V ⊕ W → Prop
  | .inl _, .inl _ | .inr _, .inr _ => True
  | _, _ => False

def Deleted (G : SimpleGraph V) (a b x y : V) : Prop :=
  G.Adj x y ∧ ¬ (x=a ∧ y=b ∨ x=b ∧ y=a)

def AfterCut (G : SimpleGraph V) (a b x y : V) :=
  Relation.ReflTransGen (Deleted G a b) x y

theorem afterCut_map {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {a b x y : V} (h : AfterCut G a b x y) : AfterCut H (e a) (e b) (e x) (e y) := by
  induction h with
  | refl => exact .refl
  | tail _ step ih =>
    apply ih.tail
    exact ⟨e.map_rel_iff.mpr step.1, by simpa only [EmbeddingLike.apply_eq_iff_eq] using step.2⟩

theorem afterCut_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (a b x y : V) : AfterCut H (e a) (e b) (e x) (e y) ↔ AfterCut G a b x y := by
  refine ⟨fun h => ?_, afterCut_map e⟩
  simpa using afterCut_map e.symm h

theorem afterCut_flip {G : SimpleGraph V} (a b x y : V) :
    AfterCut G a b x y ↔ AfterCut G b a x y := by
  have f (p q : V) (h : AfterCut G p q x y) : AfterCut G q p x y := by
    induction h with
    | refl => exact .refl
    | tail _ step ih => exact ih.tail ⟨step.1,fun bad => step.2 bad.symm⟩
  exact ⟨f a b,f b a⟩

theorem bridge_afterCut {G : SimpleGraph V} {H : SimpleGraph W}
    (cg : G.Preconnected) (ch : H.Preconnected) (s : V) (t : W) (x y : V ⊕ W) :
    AfterCut (bridge G H s t) (.inl s) (.inr t) x y ↔ SameSide x y := by
  constructor
  · intro h
    induction h with
    | refl => cases x <;> trivial
    | @tail a b _ step ih =>
      cases x <;> cases a <;> cases b <;> simp_all [SameSide,Deleted,bridge] <;> tauto
  · intro h
    cases x with
    | inl x =>
      cases y with
      | inr y => exact False.elim h
      | inl y =>
        have conn := (G.reachable_iff_reflTransGen x y).mp (cg x y)
        induction conn with
        | refl => exact .refl
        | tail _ edge ih => exact (ih trivial).tail ⟨edge,by simp⟩
    | inr x =>
      cases y with
      | inl y => exact False.elim h
      | inr y =>
        have conn := (H.reachable_iff_reflTransGen x y).mp (ch x y)
        induction conn with
        | refl => exact .refl
        | tail _ edge ih => exact (ih trivial).tail ⟨edge,by simp⟩

def Induces (G : SimpleGraph V) (label : X ⊕ X → V) (a b : V) : Prop :=
  G.Adj a b ∧ ∀ i j, AfterCut G a b (label i) (label j) ↔ SameSide i j

def UniqueConnector (G : SimpleGraph V) (label : X ⊕ X → V) (s t : V) : Prop :=
  ∀ a b, Induces G label a b → a=s ∧ b=t ∨ a=t ∧ b=s

def pairLabels (p : X → V) (q : X → W) : X ⊕ X → V ⊕ W := Sum.map p q

theorem connector_induces {G : SimpleGraph V} {H : SimpleGraph W}
    (cg : G.Preconnected) (ch : H.Preconnected) (s : V) (t : W)
    (p : X → V) (q : X → W) :
    Induces (bridge G H s t) (pairLabels p q) (.inl s) (.inr t) := by
  refine ⟨⟨rfl,rfl⟩,?_⟩
  intro i j
  rw [bridge_afterCut cg ch]
  cases i <;> cases j <;> rfl

theorem induces_map {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (p : X ⊕ X → V) (q : X ⊕ X → W) (fixes : ∀ i, e (p i) = q i)
    {a b} (h : Induces G p a b) : Induces H q (e a) (e b) := by
  refine ⟨e.map_rel_iff.mpr h.1,?_⟩
  intro i j
  rw [← fixes i,← fixes j,afterCut_iso]
  exact h.2 i j

/-- The connector is recovered from the split even when the two attached
grafts are isomorphic; one fixed left taxon determines its orientation. -/
theorem restrict_iso {G : SimpleGraph V} {H : SimpleGraph W}
    {G' : SimpleGraph V'} {H' : SimpleGraph W'}
    (cg : G.Preconnected) (ch : H.Preconnected) (cg' : G'.Preconnected) (ch' : H'.Preconnected)
    (s : V) (t : W) (s' : V') (t' : W') (p : X → V) (q : X → W) (p' : X → V') (q' : X → W')
    (a : X) (e : bridge G H s t ≃g bridge G' H' s' t')
    (fixes : ∀ i, e (pairLabels p q i) = pairLabels p' q' i)
    (unique : UniqueConnector (bridge G' H' s' t') (pairLabels p' q') (.inl s') (.inr t')) :
    ∃ f : G ≃g G', f s = s' ∧ ∀ i, f (p i) = p' i := by
  have crossed := unique _ _ (induces_map e _ _ fixes (connector_induces cg ch s t p q))
  have leftLabel (i : X) : e (.inl (p i)) = .inl (p' i) := fixes (.inl i)
  have transport (x : V ⊕ W) :
      SameSide (e (.inl (p a))) (e x) ↔ SameSide (.inl (p a) : V ⊕ W) x := by
    rw [← bridge_afterCut cg ch s t, ← afterCut_iso e]
    rcases crossed with ⟨hl,hr⟩ | ⟨hl,hr⟩
    · rw [hl,hr,bridge_afterCut cg' ch']
    · rw [hl,hr,afterCut_flip,bridge_afterCut cg' ch']
  have character (x : V ⊕ W) :
      SameSide (.inl (p' a) : V' ⊕ W') (e x) ↔ SameSide (.inl (p a) : V ⊕ W) x := by
    simpa only [leftLabel] using transport x
  have stays (x : V) : ∃ w : V', e (.inl x) = .inl w := by
    have v := (character (.inl x)).mpr trivial
    cases eq : e (.inl x) with
    | inl b => exact ⟨b,rfl⟩
    | inr b => rw [eq] at v; exact False.elim v
  let f (x : V) := (stays x).choose
  have spec (x : V) : e (.inl x) = .inl (f x) := (stays x).choose_spec
  have bij : Function.Bijective f := by
    constructor
    · intro x y eq
      exact Sum.inl.inj (e.injective (by rw [spec,spec,eq]))
    · intro w
      obtain ⟨x,hx⟩ := e.surjective (.inl w)
      have h := (character x).mp (by rw [hx];trivial)
      cases x with
      | inr _ => exact False.elim h
      | inl v => exact ⟨v,Sum.inl.inj ((spec v).symm.trans hx)⟩
  let iso : G ≃g G' :=
    { toEquiv := Equiv.ofBijective f bij
      map_rel_iff' := by
        intro x y
        change (bridge G' H' s' t').Adj (.inl (f x)) (.inl (f y)) ↔
          (bridge G H s t).Adj (.inl x) (.inl y)
        rw [← spec,← spec]
        exact e.map_rel_iff }
  refine ⟨iso,?_,fun i => Sum.inl.inj ((spec _).symm.trans (leftLabel i))⟩
  rcases crossed with ⟨hl,_⟩ | ⟨hl,_⟩
  · exact Sum.inl.inj ((spec s).symm.trans hl)
  · have h := (spec s).symm.trans hl
    contradiction

end LevelTwo
