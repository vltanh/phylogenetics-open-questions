module

public import FullTreeClosure.Column
public import FullTreeClosure.Sound

set_option autoImplicit false

@[expose] public section

namespace FullTreeClosureDraft.Proof
open Finset Relation

namespace Canonical
open scoped Classical
noncomputable section

variable {X : Type*} [DecidableEq X] [Fintype X] {P : Profile X}

def Available (P : Profile X) (s : Finset X) :=
  s = univ ∨ ∃ p, P.used p ∧ s = P.span p

abbrev Point (P : Profile X) :=
  {s : Finset X // Available P s} ⊕ ({p : Label X // ¬ P.used p} × Bool)

def top (P : Profile X) : Point P := .inl ⟨univ,.inl rfl⟩

def mark {p : Label X} (hp : P.used p) : Point P :=
  .inl ⟨P.span p,.inr ⟨p,hp,rfl⟩⟩

def name (P : Profile X) (x : X) : Point P :=
  .inl ⟨{x},.inr ⟨_,P.leaves x,(P.fixed x).symm⟩⟩

def cells : Point P → Finset X
  | .inl s => s.val
  | .inr (p,_) => p.val.val

def primary : Point P → Prop
  | .inl _ => True
  | .inr _ => False

def arc (u v : Point P) : Prop :=
  (u = top P ∧ v ≠ top P) ∨ (primary v ∧ cells v ⊂ cells u)

def level (v : Point P) := (cells v).card + if v = top P then 1 else 0

variable {u v w : Point P} {p : Label X} {x : X}

lemma primary_eq (hu : primary u) (hv : primary v) (he : cells u = cells v) : u = v := by
  cases u with
  | inr d => exact hu.elim
  | inl a =>
    cases v with
    | inr d => exact hv.elim
    | inl b => exact congrArg Sum.inl (Subtype.ext he)

lemma singleton_point (h : cells u = {x}) : u = name P x := by
  cases u with
  | inl a => exact primary_eq trivial trivial h
  | inr d =>
    have he : d.1.val = diagonal x := Subtype.ext h
    exact (d.1.property (he.symm ▸ P.leaves x)).elim

lemma not_top (h : arc u v) : v ≠ top P := by
  rintro rfl
  rcases h with k|k
  · exact k.2 rfl
  exact k.2.2 (subset_univ _)

lemma arc_sub (h : arc u v) : cells v ⊆ cells u := by
  rcases h with ⟨rfl,_⟩|⟨_,k⟩
  · exact subset_univ _
  exact k.1

lemma arc_lt (h : arc u v) : level v < level u := by
  unfold level
  rw [ite_eq_right (not_top h)]
  by_cases k : u = top P
  · rw [ite_eq_left k]
    exact Nat.lt_succ_of_le (by simpa only [Nat.add_zero] using card_le_card (arc_sub h))
  rw [ite_eq_right k]
  exact Nat.add_lt_add_right (card_lt_card (h.resolve_left (fun e => k e.1)).2) _

lemma arc_chain (e : arc u v) (g : arc v w) : arc u w := by
  rcases e with ⟨rfl,_⟩|⟨_,k⟩
  · exact .inl ⟨rfl,not_top g⟩
  rcases g with ⟨rfl,_⟩|⟨hw,l⟩
  · exact (k.2 (subset_univ _)).elim
  exact .inr ⟨hw,l.trans k⟩

lemma arc_leaf (h : x ∈ cells u) (ne : u ≠ name P x) : arc u (name P x) := by
  exact .inr ⟨trivial,Finset.ssubset_iff_subset_ne.mpr
    ⟨singleton_subset_iff.mpr h,fun e => ne (singleton_point e.symm)⟩⟩

variable [Nonempty X]

lemma inhabited_cells (u : Point P) : (cells u).Nonempty := by
  cases u with
  | inl s =>
    change s.val.Nonempty
    rcases s.property with h|⟨p,hp,h⟩
    · rw [h]
      exact univ_nonempty
    rw [h]
    exact (has_point p).mono (P.ends _ hp)
  | inr d => exact has_point _

lemma no_descend (h : arc u v) (x : X) : u ≠ name P x := by
  rintro rfl
  have k : cells v = {x} := by
    apply eq_of_subset_of_card_le (arc_sub h)
    change ({x} : Finset X).card ≤ (cells v).card
    rw [card_singleton]
    exact card_pos.mpr (inhabited_cells v)
  exact (arc_lt h).ne (congrArg level (singleton_point k))

def graph (P : Profile X) : Diagram X (Point P) where
  edge := arc
  rank := level
  down := arc_lt
  leaf := name P
  labels _ _ e := singleton_injective (congrArg cells e)
  sinks v := by
    constructor
    · intro h
      obtain ⟨x,hx⟩ := inhabited_cells v
      exact ⟨x,by_contra fun ne => h ⟨_,arc_leaf hx (Ne.symm ne)⟩⟩
    rintro ⟨x,rfl⟩ ⟨w,e⟩
    exact no_descend e x rfl

lemma rooted (P : Profile X) : (graph P).Rooted := by
  refine ⟨top P,fun v => ?_⟩
  by_cases h : v = top P
  · exact h ▸ .refl
  exact .single (show arc _ _ from .inl ⟨rfl,h⟩)

lemma branched (P : Profile X) : (graph P).NoUnary := by
  intro u v h
  by_contra! k
  obtain ⟨x,hx⟩ := inhabited_cells u
  have same (y : X) (hy : y ∈ cells u) : name P y = v :=
    k _ (arc_leaf hy (no_descend h _))
  have sub : cells u ⊆ {x} := by
    intro y hy
    exact mem_singleton.mpr ((graph P).labels ((same y hy).trans (same x hx).symm))
  exact no_descend h x (singleton_point (Subset.antisymm sub (singleton_subset_iff.mpr hx)))

end
end Canonical

end FullTreeClosureDraft.Proof
