module

public import AnchoredHybrids.Walk

set_option autoImplicit false

@[expose] public section

namespace AnchoredHybridsDraft

open Finset Relation

namespace Proof

variable {V : Type*} [DecidableEq V] {g h : DAG V} {u v w x y z a b c : V}
  {W S T : Finset V}

open scoped Classical

abbrev Off (g : DAG V) (a u x : V) := Walk g (· ≠ a) u x
abbrev Linked (g : DAG V) (u x : V) := Walk g (fun _ => True) u x

lemma only_if_off (hx : x ≠ u) (t : Off g x u x) : False := by
  rcases ReflTransGen.cases_tail t with he | ⟨_,_,e⟩
  · exact hx he
  exact e.2.1 rfl

lemma split_off (ha' : a ≠ u) (h : Linked g u x) (ha : Off g b u a) (hb : Off g a u b) :
    Off g a u x ∨ Off g b u x := by
  induction h with
  | refl => exact .inl .refl
  | @tail y z _ e ih =>
    have hab : a ≠ b := by
      intro he
      subst b
      exact only_if_off ha' ha
    by_cases hza : z = a
    · exact .inr (hza ▸ ha)
    by_cases hzb : z = b
    · exact .inl (hzb ▸ hb)
    by_cases hya : y = a
    · subst y
      exact .inr (ReflTransGen.tail ha ⟨hab,hzb,e.2.2⟩)
    by_cases hyb : y = b
    · subst y
      exact .inl (ReflTransGen.tail hb ⟨hab.symm,hza,e.2.2⟩)
    exact ih.imp (fun t => ReflTransGen.tail t ⟨hya,hza,e.2.2⟩)
      (fun t => ReflTransGen.tail t ⟨hyb,hzb,e.2.2⟩)

lemma bypass_off (h : Off g a u x) (hn : ¬ Off g a u b) : Off g b u x := by
  induction h with
  | refl => exact .refl
  | @tail y z t e ih =>
    have hy : y ≠ b := fun he => hn (he ▸ t)
    have hz : z ≠ b := fun he => hn (he ▸ ReflTransGen.tail t e)
    exact ReflTransGen.tail ih ⟨hy,hz,e.2.2⟩

noncomputable def shadow (g : DAG V) (W : Finset V) (u a : V) :=
  W.filter fun x => Linked g u x ∧ ¬ Off g a u x

@[simp] lemma mem_shadow :
    x ∈ shadow g W u a ↔ x ∈ W ∧ Linked g u x ∧ ¬ Off g a u x :=
  mem_filter

lemma nested (h : ¬ Off g a u b) : shadow g W u b ⊆ shadow g W u a := by
  intro x hx
  obtain ⟨hw,hl,hn⟩ := mem_shadow.mp hx
  exact mem_shadow.mpr ⟨hw,hl,fun t => hn (bypass_off t h)⟩

lemma overlap_nested (ha : a ≠ u)
    (hx : x ∈ shadow g W u a) (hy : x ∈ shadow g W u b) :
    shadow g W u a ⊆ shadow g W u b ∨ shadow g W u b ⊆ shadow g W u a := by
  by_cases pa : Off g b u a
  · by_cases pb : Off g a u b
    · obtain ⟨_,hl,na⟩ := mem_shadow.mp hx
      exact ((mem_shadow.mp hy).2.2 ((split_off ha hl pa pb).resolve_left na)).elim
    exact .inr (nested pb)
  exact .inl (nested pa)

end Proof

end AnchoredHybridsDraft
