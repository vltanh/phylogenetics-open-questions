module

public import BlobIsomorphism.Align
public import BlobIsomorphism.Main

set_option autoImplicit false

@[expose] public section

namespace BlobIsomorphismProof

open BlobIsomorphism

variable {V W : Type} {G : Network V} {H : Network W} {a : V} {b : W}

/-- Restriction of an isomorphism to a marked blob. -/
def restrictIso (hg : Proper G a) (hh : Proper H b) (e : Iso G H)
    (i : Positions G H a b) : Matches G H a b i := by
  refine ⟨e.val.subtypeEquiv (fun u => ?_), ?_, ?_⟩
  · exact (alignment e hg hh u).1.congr_left
  · intro u
    exact Prod.ext (e.property.1 _) (alignment e hg hh _).2
  · intro u v
    exact e.property.2 _ _

def leftPos (G : Network V) (H : Network W) (a : V) (b : W)
    (x : V) : Positions G H a b :=
  ⟨place G a x, .intro (.inl x) rfl⟩

def rightPos (G : Network V) (H : Network W) (a : V) (b : W)
    (x : W) : Positions G H a b :=
  ⟨place H b x, .intro (.inr x) rfl⟩

variable (f : ∀ i, Matches G H a b i)

def paste (u : V) : W := ((f (leftPos G H a b u)).val ⟨u, rfl⟩).val

def unpaste (v : W) : V := ((f (rightPos G H a b v)).val.symm ⟨v, rfl⟩).val

lemma paste_in (i : Positions G H a b) (u : Part G a i.val) :
    paste f u.val = ((f i).val u).val := by
  have hi : leftPos G H a b u.val = i := Subtype.ext u.property
  obtain ⟨u, hu⟩ := u
  dsimp only at hi
  subst i
  rfl

lemma unpaste_in (i : Positions G H a b) (v : Part H b i.val) :
    unpaste f v.val = ((f i).val.symm v).val := by
  have hi : rightPos G H a b v.val = i := Subtype.ext v.property
  obtain ⟨v, hv⟩ := v
  dsimp only at hi
  subst i
  rfl

def joinMaps (f : ∀ i, Matches G H a b i) : V ≃ W where
  toFun := paste f
  invFun := unpaste f
  left_inv u := by
    unfold paste
    rw [unpaste_in, Equiv.symm_apply_apply]
  right_inv v := by
    unfold unpaste
    rw [paste_in, Equiv.apply_symm_apply]

lemma paste_position (u : V) : place H b (paste f u) = place G a u :=
  ((f (leftPos G H a b u)).val ⟨u, rfl⟩).property

lemma paste_label (u : V) :
    (G.label u, pins G a u) = (H.label (paste f u), pins H b (paste f u)) :=
  (f (leftPos G H a b u)).property.1 ⟨u, rfl⟩

/-- The map constructed from the chosen blob bijections. -/
def assemble [Finite V] [Finite W] (hg : Proper G a) (hh : Proper H b)
    (f : ∀ i, Matches G H a b i) : Iso G H := by
  refine ⟨joinMaps f, fun u => congrArg Prod.fst (paste_label f u), ?_⟩
  intro u v
  change G.edge u v = H.edge (paste f u) (paste f v)
  by_cases h : place G a u = place G a v
  · let i := leftPos G H a b u
    let x : Part G a i.val := ⟨u, rfl⟩
    let y : Part G a i.val := ⟨v, h.symm⟩
    change G.edge x.val y.val = H.edge (paste f x.val) (paste f y.val)
    rw [paste_in f i x, paste_in f i y]
    exact (f i).property.2 x y
  · exact cross_agree hg hh h (by rwa [paste_position, paste_position])
      (congrArg Prod.snd (paste_label f u)) (congrArg Prod.snd (paste_label f v))

/-- Marked blob choices glue bijectively to unrestricted vertex isomorphisms. -/
def blobEquiv [Finite V] [Finite W] (hg : Proper G a) (hh : Proper H b) :
    (∀ i, Matches G H a b i) ≃ Iso G H where
  toFun := assemble hg hh
  invFun := restrictIso hg hh
  left_inv g := by
    funext i
    apply Subtype.ext
    apply Equiv.ext
    intro u
    exact Subtype.ext (paste_in g i u)
  right_inv e := by
    apply Subtype.ext
    apply Equiv.ext
    intro u
    rfl

/-- Existence is equivalent to the local tests, including one-sided positions. -/
theorem graph_correspondence {V W : Type} [Finite V] [Finite W]
    {G : Network V} {H : Network W} {a : V} {b : W}
    (hg : Proper G a) (hh : Proper H b) :
    Nonempty (Iso G H) ↔ ∀ i, Nonempty (Matches G H a b i) := by
  constructor
  · rintro ⟨e⟩ i
    exact ⟨restrictIso hg hh e i⟩
  · intro h
    exact ⟨assemble hg hh (fun i => Classical.choice (h i))⟩

/-- Exact factorisation of vertex-isomorphism counts. -/
theorem graph_count {V W : Type} [Finite V] [Finite W]
    {G : Network V} {H : Network W} {a : V} {b : W}
    [Fintype (Positions G H a b)] (hg : Proper G a) (hh : Proper H b) :
    Nat.card (Iso G H) = ∏ i, Nat.card (Matches G H a b i) := by
  classical
  let : Fintype (Iso G H) := Fintype.ofFinite _
  let : ∀ i, Fintype (Matches G H a b i) := fun _ => Fintype.ofFinite _
  simp only [Nat.card_eq_fintype_card]
  exact glue_count (Matches G H a b) (blobEquiv hg hh)

end BlobIsomorphismProof
