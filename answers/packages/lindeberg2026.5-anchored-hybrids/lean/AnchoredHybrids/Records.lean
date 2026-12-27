module

public import AnchoredHybrids.Read
public import AnchoredHybrids.Enumerate

set_option autoImplicit false

@[expose] public section

namespace AnchoredHybridsDraft

open Finset Relation

namespace Proof

variable {Y V U : Type*} [DecidableEq V] {g : DAG V} {leaf : Y ↪ V}

open scoped Classical

noncomputable def pairPoint (g : DAG V) (leaf : Y ↪ V) (p : Y × Y) : V :=
  if h : ∃ u, IsLCA g (leaf p.1) (leaf p.2) u then Classical.choose h else leaf p.1

noncomputable def sourceMark (g : DAG V) : Finset V :=
  if h : Rooted g then {Classical.choose h} else ∅

variable [Fintype Y]

noncomputable def records (g : DAG V) (leaf : Y ↪ V) : Finset V :=
  univ.image (pairPoint g leaf) ∪ univ.image leaf ∪ sourceMark g

lemma record_count (g : DAG V) (leaf : Y ↪ V) :
    (records g leaf).card ≤ markLimit (Fintype.card Y) := by
  have hs : (sourceMark g).card ≤ 1 := by
    unfold sourceMark
    split <;> simp
  unfold records
  apply le_trans (card_union_le _ _)
  refine Nat.add_le_add (le_trans (card_union_le _ _) ?_) hs
  exact Nat.add_le_add (card_image_le.trans (by simp)) (card_image_le.trans (by simp))

lemma record_leaf (x : Y) : leaf x ∈ records g leaf :=
  mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨x,mem_univ _,rfl⟩))

lemma record_root (hr : Rooted g) (leaf : Y ↪ V) :
    ∃ r ∈ records g leaf, ∀ v, Descends g r v := by
  refine ⟨Classical.choose hr,mem_union_right _ ?_,Classical.choose_spec hr⟩
  rw [sourceMark,dite_eq_left hr,mem_singleton]

lemma record_lca {p : Sym2 Y} {v : V} (h : LabelLCA g leaf p v) : v ∈ records g leaf := by
  obtain ⟨x,y,_,xy⟩ := h
  have ex : ∃ u, IsLCA g (leaf x) (leaf y) u := ⟨v,xy⟩
  refine mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨(x,y),mem_univ _,?_⟩))
  rw [pairPoint,dite_eq_left ex]
  exact unique_lca (Classical.choose_spec ex) xy

lemma leaf_below [Fintype V] (g : DAG V) (v : V) : ∃ y, Descends g v y ∧ Leaf g y := by
  let R := fun x y => TransGen (Edge g) y x
  let : IsTrans _ R := ⟨fun _ _ _ h k => TransGen.trans k h⟩
  let : Std.Irrefl R := ⟨fun x => g.acyclic x⟩
  obtain ⟨y,p,min⟩ := (Finite.wellFounded_of_trans_of_irrefl R).has_min
    {x | Descends g v x} ⟨v,.refl⟩
  exact ⟨y,p,fun w e => min w (down p (.single e)) (.single e)⟩

variable [DecidableEq U] {h : DAG U} {l : Y ↪ U} {f : U ↪ V}

structure RecordsMap (g : DAG V) (leaf : Y ↪ V) (h : DAG U) (l : Y ↪ U) (f : U ↪ V) : Prop where
  lifts : ∀ z ∈ records g leaf, ∃ i, f i = z
  names : ∀ x, f (l x) = leaf x
  paths : ∀ i j, Descends h i j ↔ Descends g (f i) (f j)

namespace RecordsMap

variable (m : RecordsMap g leaf h l f)
include m

lemma leaves [Fintype V] (hx : ∀ v, Leaf g v ↔ ∃ x, leaf x = v) :
    ∀ i, Leaf h i ↔ ∃ x, l x = i := by
  intro i
  constructor
  · intro hi
    obtain ⟨y,p,hy⟩ := leaf_below g (f i)
    obtain ⟨x,rfl⟩ := (hx _).mp hy
    exact ⟨x,(leaf_end hi ((m.paths _ _).mpr (by rw [m.names]; exact p))).symm⟩
  rintro ⟨x,rfl⟩ j e
  have path := (m.paths _ _).mp (.single e)
  have hl : Leaf g (f (l x)) := (hx _).mpr ⟨x,(m.names x).symm⟩
  exact edge_ne e (f.injective (leaf_end hl path))

lemma lca {p : Sym2 Y} {v : V} (hv : LabelLCA g leaf p v) :
    ∃ i, LabelLCA h l p i ∧ f i = v := by
  obtain ⟨i,rfl⟩ := m.lifts v (record_lca hv)
  obtain ⟨x,y,he,k⟩ := hv
  refine ⟨i,⟨x,y,he,(m.paths _ _).mpr ?_,(m.paths _ _).mpr ?_,?_⟩,rfl⟩
  · rw [m.names]
    exact k.1
  · rw [m.names]
    exact k.2.1
  intro j a b
  rw [m.paths,m.names] at a b
  exact (m.paths _ _).mpr (k.2.2 _ a b)

lemma rooted (hr : Rooted g) : Rooted h := by
  obtain ⟨r,hr,below⟩ := record_root hr leaf
  obtain ⟨i,rfl⟩ := m.lifts _ hr
  exact ⟨i,fun _ => (m.paths _ _).mpr (below _)⟩

end RecordsMap

end Proof

end AnchoredHybridsDraft
