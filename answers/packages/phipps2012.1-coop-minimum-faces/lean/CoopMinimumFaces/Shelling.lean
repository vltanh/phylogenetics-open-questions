module

public import CoopMinimumFaces.Roads

set_option autoImplicit false

@[expose] public section

namespace CoopMinimumFaces

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

namespace Filling

variable {m i j p a b c d lo hi s t : ℤ} {k l n : ℕ} {S R : Support}
  {D : Table} {h : ℤ → ℕ}

variable {E : Links} {A B : Region} {L L' : Marks} {u v w : ℕ} {r q : Road}
  {f : ℤ → Bool} {P : Family}


def Trim (m : ℤ) (S : Support) : Support := fun a b => S a b ∧ (a ≠ 0 ∨ b ≠ m)
def Prefix (i : ℤ) (S : Support) : Support := fun a b => S a b ∧ b ≤ i
def Suffix (i : ℤ) (S : Support) : Support := fun a b => S (i+a) (i+b) ∧ 0 ≤ a

theorem Suffix.transport (e : S a b) (ia : i ≤ a) :
    Suffix i S (a-i) (b-i) := by
  exact ⟨by simpa,by omega⟩

theorem Bounded.trim (H : Bounded m S) : Bounded m (Trim m S) :=
  fun _ _ e => H e.1

theorem Bounded.first (H : Bounded m S) : Bounded i (Prefix i S) :=
  fun _ _ e => ⟨(H e.1).1,(H e.1).2.1,e.2⟩

theorem Bounded.second (H : Bounded m S) : Bounded (m-i) (Suffix i S) := by
  intro a b e
  obtain ⟨_,p,q⟩ := H e.1
  exact ⟨e.2, by omega,by omega⟩

theorem Safe.mono (s : Safe m S D) (sub : ∀ x y, R x y → S x y)
    {D' : Table} (le : ∀ i j, 0 ≤ i → i < j → j ≤ m → D i j ≤ D' i j) : Safe m R D' :=
  fun _ _ _ _ _ ui it tj jm x y =>
    (s ui it tj jm (x.mono sub) (y.mono sub)).trans (le _ _ ui (it.trans_lt tj) jm)

theorem Safe.first (s : Safe m S D) (im : i < m) : Safe i (Prefix i S) D := by
  intro a b t k l au at' tb bi x y
  have sub : ∀ a b, Prefix i S a b → S a b := fun _ _ e => e.1
  exact s au at' tb (by omega) (x.mono sub) ((y.mono sub).bounds le_rfl (by omega))

theorem Pack.shift (r : Pack (Suffix i S) p lo hi k) : Pack S (i+p) (i+lo) (i+hi) k := by
  induction r with
  | nil => exact .nil
  | cons u x y v e _ ih => exact .cons (by omega) (by omega) (by omega) (by omega) e.1 ih

theorem Safe.second (s : Safe m S D) (u : 0 < i) :
    Safe (m-i) (Suffix i S) (fun a b => D (i+a) (i+b)) := by
  intro a b t k l au at' tb bm x y
  exact s (i := i+a) (j := i+b) (t := i+t) (by omega) (by omega) (by omega) (by omega)
    (x.shift.bounds (by omega) (by omega)) (y.shift.bounds le_rfl (by omega))

theorem Safe.no_cross (s : Safe m S D) (u : 0 < i) (v : i < m)
    (x : D 0 i = 1) (y : D i m = 1)
    (bd : Bounded m S) (e : Trim m S a b) (ib : i < b) : i ≤ a := by
  by_contra! ai
  obtain ⟨ua,_,bm⟩ := bd e.1
  rcases e.2 with ha|hb
  · have z := s (i := 0) (j := i) (t := 0) (by omega) (by omega) u (by omega)
      .nil (.cons (by omega) ai ib (by omega) e.1 .nil)
    omega
  · have z := s (i := i) (j := m) (t := m-1) (by omega) (by omega)
      (by omega) (by omega) (.cons (by omega) ai ib (by omega) e.1 .nil) .nil
    omega

theorem Plan.contains (H : Plan E m L A D) (u : 0 ≤ i) (v : i ≤ m) : L i ∈ A := by
  induction H generalizing i with
  | base _ a b _ =>
    rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
    · exact a
    exact b
  | @divide _ t _ _ _ _ _ _ _ _ _ _ _ _ ih jh =>
    by_cases it : i ≤ t
    · exact .inl (ih u it)
    exact .inr (by simpa using jh (i := i-t) (by omega) (by omega))
  | peel _ _ labels _ _ _ ih =>
    rw [← labels _ u v]
    exact ih u (by omega)

theorem BandColor.first (f' : BandColor m f) (v : i < m) : BandColor i f := by
  obtain ⟨a,b,e,r⟩ := f'
  exact ⟨a,b,e,fun z u y => r z u (by omega)⟩

theorem BandColor.second (f' : BandColor m f) (u : 0 < i) :
    BandColor (m-i) (fun z => f (i+z)) := by
  obtain ⟨a,b,e,r⟩ := f'
  refine ⟨a-i,b-i,e,?_⟩
  intro z uz zm
  dsimp only
  rw [r (i+z) (by omega) (by omega)]
  simp [band,show a ≤ i+z ↔ a-i ≤ z by omega,show i+z ≤ b ↔ z ≤ b-i by omega]

theorem Tight.restore (child : Tight E A m L (Trim m S)) (bd : Bounded m S)
    (u : L 0 ∈ A) (v : L m ∈ A) (edge : E (L 0) (L m)) : Tight E A m L S := by
  obtain ⟨P,route,lift⟩ := child
  let Q := fun a b => if a = 0 ∧ b = m then [(L 0,L m)] else P a b
  refine ⟨Q,?_,?_⟩
  · intro a b e
    by_cases ab : a = 0 ∧ b = m
    · obtain ⟨rfl,rfl⟩ := ab
      simpa [Q] using Uses.edge u v edge
    simp only [Q,ite_eq_right ab]
    exact route ⟨e,by omega⟩
  intro f color
  obtain ⟨c,agree,fit⟩ := lift f color
  refine ⟨c,agree,?_⟩
  intro a b e
  by_cases ab : a = 0 ∧ b = m
  · obtain ⟨rfl,rfl⟩ := ab
    have b := bd e
    simp [Q,changes,switch,agree _ b.1 (by omega),agree _ (by omega) b.2.2]
  simp only [Q,ite_eq_right ab]
  exact fit ⟨e,by omega⟩

theorem Tight.combine (ui : 0 < i) (im : i < m)
    (avoid : ∀ a b, S a b → i < b → i ≤ a)
    (overlap : ∀ z, z ∈ A → z ∈ B → z = L i)
    (mark : ∀ z, 0 ≤ z → z ≤ i → L z ∈ A)
    (mark' : ∀ z, i ≤ z → z ≤ m → L z ∈ B)
    (left : Tight E A i L (Prefix i S))
    (right : Tight E B (m-i) (fun z => L (i+z)) (Suffix i S)) : Tight E (A ∪ B) m L S := by
  obtain ⟨P,rP,p⟩ := left
  obtain ⟨Q,rQ,q⟩ := right
  let R := fun a b => if b ≤ i then P a b else Q (a-i) (b-i)
  refine ⟨R,?_,?_⟩
  · intro a b e
    unfold R
    split
    · rename_i t
      exact (rP ⟨e,t⟩).wider (fun _ x => .inl x)
    · rename_i t
      have rr := rQ (Suffix.transport e (avoid _ _ e (by omega)))
      simpa using rr.wider (B := A ∪ B) (fun _ x => .inr x)
  intro f color
  obtain ⟨x,ax,fx⟩ := p f (color.first im)
  obtain ⟨y,ay,fy⟩ := q _ (color.second ui)
  let z := fun t => if t ∈ A then x t else y t
  have first : ∀ w ∈ A, z w = x w := fun w wa => by simp [z, wa]
  have second : ∀ w ∈ B, z w = y w := by
    intro w wb
    by_cases wa : w ∈ A
    · rw [first w wa,overlap w wa wb,ax i (by omega) le_rfl]
      simpa using (ay 0 le_rfl (by omega)).symm
    simp [z,wa]
  refine ⟨z,?_,?_⟩
  · intro w uw wm
    by_cases wi : w ≤ i
    · exact (first _ (mark _ uw wi)).trans (ax w uw wi)
    rw [second _ (mark' _ (by omega) wm)]
    simpa using ay (w-i) (by omega) (by omega)
  intro a b e
  unfold R
  split
  · rename_i t
    exact ((rP ⟨e,t⟩).congr first).trans (fx ⟨e,t⟩)
  · rename_i t
    have e' := Suffix.transport e (avoid _ _ e (by omega))
    rw [(rQ e').congr second]
    simpa [switch] using fy e'

theorem Tight.single (ne : L 0 ≠ L 1) (u : L 0 ∈ A) (v : L 1 ∈ A)
    (edge : E (L 0) (L 1)) (bd : Bounded 1 S) : Tight E A 1 L S := by
  refine ⟨fun _ _ => [(L 0,L 1)],?_,?_⟩
  · intro a b e
    have := bd e
    have ha : a = 0 := by omega
    have hb : b = 1 := by omega
    subst a b
    exact .edge u v edge
  intro f _
  let x := fun w => if w = L 0 then f 0 else f 1
  have eq : Traces 1 L f x := by
    intro a u v
    rcases show a = 0 ∨ a = 1 by omega with rfl|rfl <;> simp [x,ne.symm]
  refine ⟨x,eq,?_⟩
  intro a b e
  have := bd e
  have ha : a = 0 := by omega
  have hb : b = 1 := by omega
  simp [ha,hb,switch,changes,x,ne.symm]

theorem Plan.routes (plan : Plan E m L A D) (bd : Bounded m S) (s : Safe m S D) :
    Tight E A m L S := by
  induction plan generalizing S with
  | base ne u v e => exact Tight.single ne u v e bd
  | @divide m i L A B D ui im e overlap left right first second ih jh =>
    have ma : ∀ z, 0 ≤ z → z ≤ i → L z ∈ A := fun _ u v => first.contains u v
    have mb : ∀ z, i ≤ z → z ≤ m → L z ∈ B :=
      fun z _ _ => by simpa using second.contains (i := z-i) (by omega) (by omega)
    have safe : Safe m (Trim m S) D := s.mono (fun _ _ e => e.1) (fun _ _ _ _ _ => le_rfl)
    refine Tight.restore ?_ bd (.inl (ma _ le_rfl ui.le)) (.inr (mb _ im.le le_rfl)) e
    exact Tight.combine ui im (fun _ _ t => s.no_cross ui im left right bd t) overlap ma mb
      (ih bd.trim.first (safe.first im)) (jh bd.trim.second (safe.second ui))
  | @peel m L L' A D D' h size e labels le geo child ih =>
    have H : Cap m (Trim m S) D' h :=
      ⟨geo,size,fun _ _ e => ⟨(bd e.1).1,(bd e.1).2.1,(bd e.1).2.2,e.2⟩,
        s.mono (fun _ _ e => e.1) le⟩
    have u := child.contains (i := 0) le_rfl (by omega)
    have v := child.contains (i := m) (by omega) (by omega)
    rw [labels _ le_rfl (by omega)] at u
    rw [labels _ (by omega) le_rfl] at v
    exact (H.collapse labels (ih H.bound_exposed H.safe_exposed)).restore bd u v e

end Filling

end
end CoopMinimumFaces
