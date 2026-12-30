module

public import CharacterAnchors.Pools

set_option autoImplicit false

@[expose] public section

namespace CharacterAnchors

open Finset Relation

variable {n : ℕ} {E : Extension n} {B : Network n} {G : Genome} {P : Finset (Fin n)}

def insertTip (B : Network n) (G : Genome) (P : Finset (Fin n)) : Extension n :=
  { old := Fin.castSuccEmb
    leaf := Fin.last n
    network := {
      root := B.root.castSucc
      arcs := (B.arcs.image fun a => (a.1.castSucc,a.2.castSucc)) ∪
        (P.image fun p => (p.castSucc,Fin.last n))
      observed := insert (Fin.last n) (B.observed.image Fin.castSucc)
      mutated := Fin.lastCases (motive := fun _ => Genome) G B.mutated
      origin := Fin.lastCases (motive := fun _ => Genome) (newOrigin B G) B.origin } }

lemma insertTip_extends (B : Network n) (G : Genome) (P : Finset (Fin n)) :
    Extends (insertTip B G P) B G P ∧
      (insertTip B G P).network.origin (insertTip B G P).leaf = newOrigin B G := by
  have ne : ∀ v : Fin n, Fin.last n ≠ v.castSucc :=
    fun _ => (Fin.castSucc_ne_last _).symm
  unfold Extends
  simp only [insertTip,Fin.coe_castSuccEmb,Fin.lastCases_last,Fin.lastCases_castSucc]
  refine ⟨⟨?_,trivial,?_,mem_insert_self _ _,trivial,?_,?_⟩,trivial⟩
  · intro x
    cases x using Fin.lastCases with
    | last => simp
    | cast i => simp
  · ext v
    simp [Children]
  · intro v
    simp [Arc]
  intro v w
  simp [Arc,ne]

namespace Extends

variable {u v x : Fin n} {y : Fin (n+1)}

lemma total (e : Extends E B G P) (y : Fin (n+1)) :
    y = E.leaf ∨ ∃ v, E.old v = y := or_iff_not_imp_right.mpr (e.1 y).mpr

lemma old_ne (e : Extends E B G P) (v : Fin n) : E.old v ≠ E.leaf :=
  fun eq => (e.1 _).mp eq ⟨v,rfl⟩

lemma root_eq (e : Extends E B G P) : E.network.root = E.old B.root := e.2.1

lemma tip (e : Extends E B G P) : Leaf E.network E.leaf := e.2.2.1

lemma sampled (e : Extends E B G P) : E.leaf ∈ E.network.observed := e.2.2.2.1

lemma genome (e : Extends E B G P) : E.network.mutated E.leaf = G := e.2.2.2.2.1

lemma seen (e : Extends E B G P) (v : Fin n) : E.old v ∈ E.network.observed ↔ v ∈ B.observed :=
  (e.2.2.2.2.2.1 v).1

lemma mutated (e : Extends E B G P) (v : Fin n) :
    E.network.mutated (E.old v) = B.mutated v := (e.2.2.2.2.2.1 v).2.1

lemma origin (e : Extends E B G P) (v : Fin n) :
    E.network.origin (E.old v) = B.origin v := (e.2.2.2.2.2.1 v).2.2.1

lemma enters (e : Extends E B G P) (v : Fin n) :
    Arc E.network (E.old v) E.leaf ↔ v ∈ P := (e.2.2.2.2.2.1 v).2.2.2

lemma old_arc (e : Extends E B G P) (u v : Fin n) :
    Arc E.network (E.old u) (E.old v) ↔ Arc B u v := e.2.2.2.2.2.2 u v

lemma parent_old (e : Extends E B G P) (a : Arc E.network y (E.old v)) :
    ∃ u, E.old u = y ∧ Arc B u v := by
  rcases e.total y with rfl | ⟨u,rfl⟩
  · exact (no_child e.tip a).elim
  exact ⟨u,rfl,(e.old_arc _ _).mp a⟩

lemma parents (e : Extends E B G P) (v : Fin n) :
    Parents E.network (E.old v) = (Parents B v).map E.old := by
  ext y
  rw [parent_iff,mem_map]
  constructor
  · intro ey
    obtain ⟨u,eq,h⟩ := e.parent_old ey
    exact ⟨u,parent_iff.mpr h,eq⟩
  rintro ⟨u,hu,rfl⟩
  exact (e.old_arc _ _).mpr (parent_iff.mp hu)

lemma tip_parents (e : Extends E B G P) : Parents E.network E.leaf = P.map E.old := by
  ext y
  rw [parent_iff,mem_map]
  constructor
  · intro ey
    rcases e.total y with rfl | ⟨u,rfl⟩
    · exact (no_child e.tip ey).elim
    exact ⟨u,(e.enters _).mp ey,rfl⟩
  rintro ⟨u,hu,rfl⟩
  exact (e.enters _).mpr hu

lemma normal_old (e : Extends E B G P) (v : Fin n) :
    Normal E.network (E.old v) ↔ Normal B v := by simp [Normal,e.parents]

lemma hybrid_old (e : Extends E B G P) (v : Fin n) :
    Hybrid E.network (E.old v) ↔ Hybrid B v := by simp [Hybrid,e.parents]

lemma anc (e : Extends E B G P) (p : Anc B u v) : Anc E.network (E.old u) (E.old v) := by
  induction p with
  | refl => exact .refl
  | tail _ a ih => exact ReflTransGen.tail ih ((e.old_arc _ _).mpr a)

lemma anc_reverse (e : Extends E B G P)
    (p : Anc E.network (E.old u) y) (eq : E.old v = y) : Anc B u v := by
  induction p generalizing v with
  | refl => rw [E.old.injective eq]; exact .refl
  | tail _ a ih =>
    subst_vars
    obtain ⟨z,eq',zv⟩ := e.parent_old a
    exact (ih eq').tail zv

lemma anc_tip (e : Extends E B G P) (p : Anc E.network (E.old u) E.leaf) :
    ∃ v ∈ P, Anc B u v := by
  rcases p.cases_tail with eq|⟨z,uz,zx⟩
  · exact (e.old_ne u eq.symm).elim
  rcases e.total z with rfl|⟨v,rfl⟩
  · exact (no_child e.tip zx).elim
  exact ⟨v,(e.enters _).mp zx,e.anc_reverse uz rfl⟩

lemma normalPath (e : Extends E B G P) (p : NormalPath B u v) :
    NormalPath E.network (E.old u) (E.old v) := by
  induction p with
  | refl => exact .refl
  | tail _ a ih =>
    exact ReflTransGen.tail ih ⟨(e.old_arc _ _).mpr a.1,(e.normal_old _).mpr a.2⟩

end Extends

end CharacterAnchors
