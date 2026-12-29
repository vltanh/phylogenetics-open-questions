module

public import ReflectiveLevel.HardDefs
public import ReflectiveLevel.Kernel

set_option autoImplicit false

@[expose] public section

namespace ReflectiveLevel.Hard

open Finset Relation

open Sum

variable {W V X M : Type} {E R : W → W → Prop} {ρ v w a b c u t : W}
    {L : X → W} {p : V → W} {q : M → W} {i j : V} {x y : M}

def Forced (E : W → W → Prop) (u v : W) := ∀ R, Sel E R → Path R u v

lemma Forced.path (h : Forced E u v) : Path E u v := by
  obtain ⟨S,s⟩ := exists_sel E
  exact path_sub s.sub (h _ s)

lemma Forced.trans (h : Forced E u v) (g : Forced E v w) : Forced E u w :=
  fun _ s => (h _ s).trans (g _ s)

lemma Forced.refl : Forced E v v := fun _ _ => .refl

def Witness (E : W → W → Prop) (a b c : W) := ∃ S, Sel E S ∧ Close S a b c

def FreeJoin (E : W → W → Prop) (q : M → W) (w : W) := Join E w ∧ ∀ m, q m ≠ w

def Fresh (E : W → W → Prop) (p : V → W) (q : M → W) (i : V) (w : W) :=
  Path E (p i) w ∧ ∀ v, FreeJoin E q v → Path E (p i) v → ¬ Path E v w

lemma Fresh.back (h : Fresh E p q i w) (a : Path E (p i) v) (b : Path E v w) :
    Fresh E p q i v :=
  ⟨a,fun _ t c d => h.2 _ t c (d.trans b)⟩

lemma Fresh.terminal (h : Fresh E p q i w) (a : Join E w) : ∃ x, q x = w := by
  by_contra! no
  exact h.2 w ⟨a,no⟩ h.1 .refl

lemma Fresh.last (h : Fresh E p q i w) :
    ∃ z, (z = inl i ∨ ∃ x, z = inr x) ∧ Path E (p i) (Sum.elim p q z) ∧ Forced E (Sum.elim p q z) w := by
  have r := h.1
  induction r with
  | refl => exact ⟨inl i,.inl rfl,.refl,.refl⟩
  | @tail a b r e ih =>
    by_cases hb : Join E b
    · obtain ⟨x,eq⟩ := h.terminal hb
      exact ⟨inr x,.inr ⟨x,rfl⟩,by simp only [Sum.elim_inr,eq];exact h.1,by simp only [Sum.elim_inr,eq];exact .refl⟩
    obtain ⟨z,o,c,d⟩ := ih (h.back r (.single e))
    exact ⟨z,o,c,fun _ s => (d _ s).tail (s.keeps e (not_not.mp hb))⟩

structure Tokens (E : W → W → Prop) (p : V → W) (q : M → W)
    (label : V ⊕ M → W) : Prop where
  pinned : ∀ z, Forced E (Sum.elim p q z) (label z)
  single : ∀ z i, Forced E (Sum.elim p q z) (label (inl i)) → z = inl i
  separate : ∀ z t x, z ≠ t → z ≠ inr x → t ≠ inr x →
    Witness E (label z) (label t) (label (inr x))

variable {label : V ⊕ M → W}

lemma Tokens.only (g : Tokens E p q label) (h : Fresh E p q i (p j)) : i = j := by
  obtain ⟨a,r,_,t⟩ := h.last
  have eq := g.single a j (t.trans (g.pinned (inl j)))
  rcases r with rfl|⟨m,rfl⟩
  · exact Sum.inl.inj eq
  contradiction

lemma compare_branch (s : Sel E R) (a : Path R u v) (b : Path R w t)
    (x : Path R u c ∨ Path R w c) (p : Close R v t c) :
    Path E u w ∨ Path E w u := by
  obtain ⟨z,d,e,no⟩ := p
  rcases x with h|h
  · have r := (same_branch s a d).resolve_right (fun q => no (q.trans h))
    exact (same_branch s (r.trans e) b).imp (path_sub s.sub) (path_sub s.sub)
  have r := (same_branch s b e).resolve_right (fun q => no (q.trans h))
  exact (same_branch s a (r.trans d)).imp (path_sub s.sub) (path_sub s.sub)

lemma entered (g : Frame E ρ) (s : Sel E R) (e : E a v) (f : E b v) (ab : a ≠ b) :
    R a v ∨ R b v := by
  obtain ⟨x,w⟩ := s.enter e
  rcases g.pin v e f (s.sub w) ab with rfl|rfl
  · exact .inl w
  exact .inr w

lemma Tokens.parents (g : Tokens E p q label) (d : Frame E ρ)
    (e : E a (q x)) (f : E b (q x)) (ab : a ≠ b)
    {z t : V ⊕ M} (c : Forced E (Sum.elim p q z) a) (h : Forced E (Sum.elim p q t) b) :
    Path E (Sum.elim p q z) (Sum.elim p q t) ∨ Path E (Sum.elim p q t) (Sum.elim p q z) := by
  by_cases ne : z = t
  · subst z; exact .inl .refl
  have zx : z ≠ inr x := by rintro rfl;exact dag_edge d.dag e c.path
  have tx : t ≠ inr x := by rintro rfl;exact dag_edge d.dag f h.path
  obtain ⟨R,s,y⟩ := g.separate _ _ _ ne zx tx
  refine compare_branch s (g.pinned z _ s) (g.pinned t _ s) ?_ y
  exact (entered d s e f ab).imp
    (fun u => ((c _ s).tail u).trans (g.pinned (inr x) _ s))
    (fun u => ((h _ s).tail u).trans (g.pinned (inr x) _ s))

lemma Tokens.unique [Fintype W] (g : Tokens E p q label) (d : Frame E ρ)
    (a : Fresh E p q i w) (b : Fresh E p q j w) : i = j := by
  induction eq : depth E w using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    rcases a.1.cases_tail with hx|⟨u,s,e⟩
    · subst w;exact (g.only b).symm
    rcases b.1.cases_tail with hx|⟨v,t,f⟩
    · subst w;exact g.only a
    have fu := a.back s (.single e)
    have fv := b.back t (.single f)
    have smaller {z} (c : Path E z u) : depth E z < n :=
      eq ▸ lt_of_le_of_lt (depth_le d.dag c) (depth_inc d.dag e)
    by_cases uv : u = v
    · subst v; exact ih _ (smaller .refl) fu fv rfl
    obtain ⟨x,rfl⟩ := a.terminal (fun one => uv (one e f))
    obtain ⟨z,_,l,r⟩ := fu.last
    obtain ⟨o,_,m,h⟩ := fv.last
    rcases g.parents d e f uv r h with p|p
    · have small := lt_of_le_of_lt (depth_le d.dag h.path) (depth_inc d.dag f)
      rw [eq] at small
      exact ih _ small (b:=fv.back m h.path)
        (a.back (l.trans p) (h.path.tail f)) rfl
    exact ih _ (smaller r.path) (fu.back l r.path)
      (b.back (m.trans p) (r.path.tail e)) rfl

lemma degree_two [Fintype W] (d : Frame E ρ) (w) : (region (Inp E w)).card ≤ 2 := by
  by_cases e : One (Inp E w)
  · exact (one_iff.mp e).trans (by decide)
  exact (card_of_two (d.pin w) e).le

noncomputable def fees [Fintype W] [Fintype V] (E : W → W → Prop) (p : V → W)
    (q : M → W) : Finset V := by
  classical
  exact (region (FreeJoin E q)).biUnion fun w =>
    (region (Inp E w)).biUnion fun u => region fun i => Fresh E p q i u

lemma fees_mem [Fintype W] [Fintype V] (e : FreeJoin E q w) (a : E v w)
    (h : Fresh E p q i v) : i ∈ fees E p q := by
  classical
  exact mem_biUnion.mpr ⟨w,mem_region.mpr e,
    mem_biUnion.mpr ⟨v,mem_region.mpr a,mem_region.mpr h⟩⟩

lemma fees_card [Fintype W] [Fintype V] (g : Tokens E p q label) (d : Frame E ρ) :
    (fees E p q).card ≤ (region (FreeJoin E q)).card * 2 := by
  classical
  apply card_biUnion_le_card_mul
  intro w _
  refine (card_biUnion_le_card_mul _ _ 1 ?_).trans (by simpa using degree_two d w)
  intro v _
  apply card_le_one.mpr
  intro i h j l
  simp only [mem_region] at h l
  exact g.unique d h l

lemma no_fee [Fintype W] [Fintype V] (d : Frame E ρ)
    (a : ∀ i, ¬ Join E (p i)) (h : i ∉ fees E p q) (r : Path E (p i) v) :
    Fresh E p q i v := by
  refine ⟨r,?_⟩
  intro w e x t
  clear t
  induction eq : depth E w using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    rcases x.cases_tail with hx|⟨u,s,f⟩
    · subst w;exact a _ e.1
    refine h (fees_mem e f ⟨s,?_⟩)
    intro z b q t
    have less := lt_of_le_of_lt (depth_le d.dag t) (depth_inc d.dag f)
    rw [eq] at less
    exact ih _ less z b q rfl

lemma free_mass [Fintype W] [Fintype M] (joins_t : ∀ m, Join E (q m))
    (inj : Function.Injective q) :
    (region (FreeJoin E q)).card + Fintype.card M = mass E := by
  classical
  have eq : region (FreeJoin E q) = joins E \ (univ.image q) := by
    ext i
    simp [FreeJoin]
  rw [eq,card_sdiff_of_subset,card_image_of_injective _ inj,card_univ]
  · have le : (univ.image q).card ≤ (joins E).card := by
      apply card_le_card
      intro a ha
      obtain ⟨x,_,rfl⟩ := mem_image.mp ha
      exact mem_joins.mpr (joins_t x)
    rw [card_image_of_injective _ inj,card_univ] at le
    exact Nat.sub_add_cancel le
  intro a ha
  obtain ⟨x,_,rfl⟩ := mem_image.mp ha
  exact mem_joins.mpr (joins_t x)

end ReflectiveLevel.Hard
