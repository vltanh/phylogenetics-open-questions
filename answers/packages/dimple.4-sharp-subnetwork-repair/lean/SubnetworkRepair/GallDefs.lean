module

public import SubnetworkRepair.MergerDefs

set_option autoImplicit false

@[expose] public section

namespace SubnetworkRepairDraft

structure Triple (L : Type*) where
  h : L
  x : L
  y : L
  hx : h ≠ x
  hy : h ≠ y
  xy : x ≠ y

structure Gall (L : Type*) where
  hybrid : L
  before : L → L → Prop
  ordinary : ∀ a b, before a b → a ≠ hybrid ∧ b ≠ hybrid ∧ a ≠ b
  transitive : ∀ a b c, before a b → before b c → before a c
  arms : ∃ arm : L → Bool, ∀ a b, a ≠ hybrid → b ≠ hybrid → a ≠ b →
    ((before a b ∨ before b a) ↔ arm a = arm b)

structure GallRecord (L : Type*) where
  marker : L → L → Prop
  order : L → L → L → Prop
  rooted : L → L → L → Prop

noncomputable instance gallRecordEq {L : Type*} : DecidableEq (GallRecord L) :=
  Classical.typeDecidableEq _

variable {I L : Type*}

def GallRecord.project [DecidableEq L] (v : GallRecord L) (S : Finset L) : GallRecord L where
  marker h x := h ∈ S ∧ x ∈ S ∧ v.marker h x
  order h x y := h ∈ S ∧ x ∈ S ∧ y ∈ S ∧ v.order h x y
  rooted x y z := x ∈ S ∧ y ∈ S ∧ z ∈ S ∧ v.rooted x y z

def Gall.code (g : Gall L) : GallRecord L where
  marker h x := h = g.hybrid ∧ x ≠ h
  order h x y := h = g.hybrid ∧ g.before x y
  rooted x y z := x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ z ≠ g.hybrid ∧
    (g.before x y ∨ g.before y x) ∧ ¬g.before x z ∧ ¬g.before y z

def Gall.view [DecidableEq L] (g : Gall L) (S : Finset L) : GallRecord L :=
  g.code.project S

def Triple.labels [DecidableEq L] (q : Triple L) : Finset L := {q.h,q.x,q.y}

def Triple.swapped (q : Triple L) : Triple L :=
  ⟨q.h,q.y,q.x,q.hy,q.hx,q.xy.symm⟩

def Triple.other (q : Triple L) (a : L) : Prop :=
  a ≠ q.h ∧ a ≠ q.x ∧ a ≠ q.y

def Triple.swapOrder [LinearOrder L] (q : Triple L) (a b : L) : Prop :=
  (a = q.x ∧ b = q.y) ∨ (q.other a ∧ q.other b ∧ a < b)

abbrev Candidates (L : Type*) (allowed : L → Prop) := {g : Gall L // allowed g.hybrid}
abbrev Required (L : Type*) (allowed : L → Prop) := {q : Triple L // allowed q.h}

def gallCoverage [Fintype I] [DecidableEq L] {allowed : L → Prop}
    (schedule : I → Finset L) (q : Required L allowed) : Finset I :=
  Finset.univ.filter (fun i => q.val.labels ⊆ schedule i)

def gallTrinet [DecidableEq L] {allowed : L → Prop} (g : Candidates L allowed)
    (q : Required L allowed) : GallRecord L :=
  g.val.view q.val.labels

def gallProject [DecidableEq L] {allowed : L → Prop} (_ : I) (v : GallRecord L)
    (q : Required L allowed) : GallRecord L :=
  v.project q.val.labels

def gallMerger [Fintype I] [DecidableEq L] (schedule : I → Finset L)
    (allowed : L → Prop) : Merger I (GallRecord L) (Candidates L allowed) Unit Unit where
  record g i := g.val.view (schedule i)
  guide _ := ()
  legal _ _ := True
  valid _ _ := trivial
  event _ _ := True
  support g _ := Finset.univ.filter (fun i =>
    g.val.hybrid ∈ schedule i ∧ ∃ x ∈ schedule i, x ≠ g.val.hybrid)

end SubnetworkRepairDraft
