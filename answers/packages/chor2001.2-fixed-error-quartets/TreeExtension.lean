module

public import Mathlib.Tactic

@[expose] public section

namespace QuartetThreshold

inductive Tree (α : Type*) where
  | leaf (taxon : α)
  | fork (left right : Tree α)
  deriving DecidableEq

namespace Tree

variable {α : Type*}

/-- Suppress a unary branch after restricting a tree. -/
def join : Option (Tree α) → Option (Tree α) → Option (Tree α)
  | none, b => b
  | a, none => a
  | some a, some b => some (.fork a b)

def restrict (P : α → Bool) : Tree α → Option (Tree α)
  | leaf x => if P x then some (leaf x) else none
  | fork a b => join (restrict P a) (restrict P b)

/-- Insert one leaf above a subtree or below an existing fork. -/
inductive Insert (x : α) : Tree α → Tree α → Prop where
  | topL (a) : Insert x a (fork (leaf x) a)
  | topR (a) : Insert x a (fork a (leaf x))
  | left {a a'} (b) : Insert x a a' → Insert x (fork a b) (fork a' b)
  | right (a) {b b'} : Insert x b b' → Insert x (fork a b) (fork a b')

@[simp] theorem join_none_left (b : Option (Tree α)) : join none b = b := by cases b <;> rfl
@[simp] theorem join_none_right (a : Option (Tree α)) : join a none = a := by cases a <;> rfl

/-- A new private leaf leaves every previous induced topology intact. -/
theorem Insert.forget {x : α} {a b : Tree α} (i : Insert x a b) (P : α → Bool)
    (hx : P x = false) : restrict P b = restrict P a := by
  induction i with
  | topL | topR => simp [restrict, hx]
  | left _ _ ih | right _ _ ih => simp [restrict, ih]

/-- Any insertion on the restriction can be lifted to an insertion on the full tree.
The unchanged labels can include arbitrarily many taxa outside the current bag. -/
theorem lift_insert (P : α → Bool) {x : α} (hx : P x = true) (a : Tree α)
    {u v : Tree α} (h : restrict P a = some u) (ins : Insert x u v) :
    ∃ b, Insert x a b ∧ restrict P b = some v := by
  induction a generalizing u v with
  | leaf y =>
    simp only [restrict] at h
    split at h
    · have he := Option.some.inj h
      subst u
      cases ins with
      | topL => exact ⟨_, Insert.topL _, by simp [restrict, hx, ‹P y = true›, join]⟩
      | topR => exact ⟨_, Insert.topR _, by simp [restrict, hx, ‹P y = true›, join]⟩
    · contradiction
  | fork a b ia ib =>
    cases ha : restrict P a with
    | none =>
      cases hb : restrict P b with
      | none => simp [restrict, ha, hb] at h
      | some b' =>
        have he : b' = u := by simpa [restrict, ha, hb] using h
        subst u
        obtain ⟨new, step, fit⟩ := ib hb ins
        exact ⟨fork a new, Insert.right a step, by simp [restrict, ha, fit]⟩
    | some a' =>
      cases hb : restrict P b with
      | none =>
        have he : a' = u := by simpa [restrict, ha, hb] using h
        subst u
        obtain ⟨new, step, fit⟩ := ia ha ins
        exact ⟨fork new b, Insert.left b step, by simp [restrict, hb, fit]⟩
      | some b' =>
        have he : fork a' b' = u := by simpa [restrict, ha, hb, join] using h
        subst u
        cases ins with
        | topL => exact ⟨_, Insert.topL _, by simp [restrict, hx, ha, hb, join]⟩
        | topR => exact ⟨_, Insert.topR _, by simp [restrict, hx, ha, hb, join]⟩
        | left _ step =>
          obtain ⟨new, ins', fit⟩ := ia ha step
          exact ⟨fork new b, Insert.left b ins', by simp [restrict, fit, hb, join]⟩
        | right _ step =>
          obtain ⟨new, ins', fit⟩ := ib hb step
          exact ⟨fork a new, Insert.right a ins', by simp [restrict, fit, ha, join]⟩

/-- A child bag can bring several fresh leaves. Its insertion sequence is lifted
while preserving the previous subtree on all labels from the parent side. -/
inductive Extend (new : α → Prop) : Tree α → Tree α → Prop where
  | refl (a) : Extend new a a
  | step {a b c x} : Extend new a b → new x → Insert x b c → Extend new a c

theorem lift_extension (P R : α → Bool) {a u v : Tree α} (h : restrict P a = some u)
    (steps : Extend (fun x => P x = true ∧ R x = false) u v) :
    ∃ b, restrict P b = some v ∧ restrict R b = restrict R a := by
  induction steps with
  | refl => exact ⟨a, h, rfl⟩
  | step _ hx step ih =>
    obtain ⟨old, fit, keep⟩ := ih
    obtain ⟨new, moved, fin⟩ := lift_insert P hx.1 old fit step
    exact ⟨new, fin, (moved.forget R hx.2).trans keep⟩

def All (p : α → Prop) : Tree α → Prop
  | leaf x => p x
  | fork a b => All p a ∧ All p b

theorem restrict_full (P : α → Bool) (a : Tree α) (keep : All (fun x => P x = true) a) :
    restrict P a = some a := by
  induction a with
  | leaf x => simp [restrict, show P x = true from keep]
  | fork a b ia ib => simp [restrict, ia keep.1, ib keep.2, join]

theorem restrict_empty_iff (P : α → Bool) (a : Tree α) :
    restrict P a = none ↔ All (fun x => P x = false) a := by
  induction a with
  | leaf x => cases h : P x <;> simp [restrict, All, h]
  | fork a b ia ib =>
    simp only [restrict, All, ← ia, ← ib]
    cases restrict P a <;> cases restrict P b <;> simp [join]

theorem Extend.trans {Q : α → Prop} {a b c : Tree α} (i : Extend Q a b) (j : Extend Q b c) :
    Extend Q a c := by
  induction j with
  | refl => exact i
  | step _ hx ins ih => exact ih.step hx ins

theorem Extend.left {Q : α → Prop} {a a' : Tree α} (i : Extend Q a a') (b : Tree α) :
    Extend Q (fork a b) (fork a' b) := by
  induction i with
  | refl => exact .refl _
  | step _ hx ins ih => exact ih.step hx (ins.left b)

theorem Extend.right {Q : α → Prop} {b b' : Tree α} (i : Extend Q b b') (a : Tree α) :
    Extend Q (fork a b) (fork a b') := by
  induction i with
  | refl => exact .refl _
  | step _ hx ins ih => exact ih.step hx (ins.right a)

theorem add_private {Q : α → Prop} (a : Tree α) (qa : All Q a) (b : Tree α) :
    Extend Q b (fork a b) ∧ Extend Q b (fork b a) := by
  induction a generalizing b with
  | leaf x => exact ⟨(Extend.refl (new := Q) _).step qa (.topL _), (Extend.refl (new := Q) _).step qa (.topR _)⟩
  | fork l r il ir =>
    exact ⟨(ir qa.2 b).1.trans ((il qa.1 r).1.left b),
      (il qa.1 b).2.trans ((ir qa.2 l).2.right b)⟩

theorem All.and {P Q : α → Prop} {a : Tree α} (p : All P a) (q : All Q a) :
    All (fun x => P x ∧ Q x) a := by
  induction a with
  | leaf => exact ⟨p, q⟩
  | fork a b ia ib => exact ⟨ia p.1 q.1, ib p.2 q.2⟩

theorem extend_from_restriction (R : α → Bool) (Q : α → Prop) (a : Tree α)
    (allQ : All Q a) {c : Tree α} (e : restrict R a = some c) :
    Extend (fun x => Q x ∧ R x = false) c a := by
  induction a generalizing c with
  | leaf x =>
    simp only [restrict] at e
    split at e
    · exact Option.some.inj e ▸ .refl _
    · contradiction
  | fork a b ia ib =>
    cases ha : restrict R a with
    | none =>
      cases hb : restrict R b with
      | none => simp [restrict, ha, hb] at e
      | some b' =>
        have eq : b' = c := by simpa [restrict, ha, hb] using e
        subst c
        exact (ib allQ.2 hb).trans (add_private a
          (All.and allQ.1 ((restrict_empty_iff R a).mp ha)) b).1
    | some a' =>
      cases hb : restrict R b with
      | none =>
        have eq : a' = c := by simpa [restrict, ha, hb] using e
        subst c
        exact (ia allQ.1 ha).trans (add_private b
          (All.and allQ.2 ((restrict_empty_iff R b).mp hb)) a).2
      | some b' =>
        have eq : fork a' b' = c := by simpa [restrict, ha, hb, join] using e
        subst c
        exact ((ia allQ.1 ha).left b').trans ((ib allQ.2 hb).right a)

/-- Two represented binary trees with the same restriction to their overlap have
a simultaneous extension. Admitted intersections include the empty tree. -/
theorem amalgamation (L R : α → Bool) (a b : Tree α)
    (left : All (fun x => L x = true) a) (right : All (fun x => R x = true) b)
    (agree : restrict R a = restrict L b) :
    ∃ t : Tree α, restrict L t = some a ∧ restrict R t = some b := by
  cases ha : restrict R a with
  | none =>
    have hb : restrict L b = none := agree.symm.trans ha
    exact ⟨fork a b, by simp [restrict, restrict_full L a left, hb],
      by simp [restrict, ha, restrict_full R b right]⟩
  | some c =>
    have hb : restrict L b = some c := agree.symm.trans ha
    have steps := extend_from_restriction L (fun x => R x = true) b right hb
    obtain ⟨t, rt, lt'⟩ := lift_extension R L ha steps
    exact ⟨t, lt'.trans (restrict_full L a left), rt⟩

end Tree
end QuartetThreshold
