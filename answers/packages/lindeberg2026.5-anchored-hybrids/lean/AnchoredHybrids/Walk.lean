module

public import AnchoredHybrids.Force

set_option autoImplicit false

@[expose] public section

namespace AnchoredHybridsDraft

open Finset Relation

namespace Proof

variable {V : Type*} [DecidableEq V]
  {g : DAG V} {a b c u v w x y z : V} {P Q : V → Prop}

def Walk (g : DAG V) (P : V → Prop) (x y : V) :=
  ReflTransGen (fun u v => P u ∧ P v ∧ (Edge g u v ∨ Edge g v u)) x y

def SingleDelete (P : V → Prop) := ∀ ⦃x y⦄, ¬ P x → ¬ P y → x = y

def Together (g : DAG V) (x y : V) :=
  ∀ P : V → Prop, SingleDelete P → P x → P y → Walk g P x y

omit [DecidableEq V] in
lemma SingleDelete.keep (h : SingleDelete P) (hu : ¬ P u) (hx : x ≠ u) : P x :=
  by_contra fun he => hx (h he hu)

lemma Walk.flip (h : Walk g P x y) : Walk g P y x := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact ReflTransGen.head ⟨e.2.1,e.1,e.2.2.symm⟩ ih

lemma Walk.join (h : Walk g P x y) (k : Walk g P y z) : Walk g P x z :=
  ReflTransGen.trans h k

lemma Walk.relax (h : Walk g P x y) (k : ∀ x, P x → Q x) : Walk g Q x y :=
  ReflTransGen.mono (fun _ _ e => ⟨k _ e.1,k _ e.2.1,e.2.2⟩) _ _ h

lemma directed_walk (e : Descends g x y)
    (k : ∀ u, Descends g x u → Descends g u y → P u) : Walk g P x y := by
  induction e with
  | refl => exact .refl
  | @tail a b t f ih =>
    have hf : Descends g a b := .single f
    exact ReflTransGen.tail (ih (fun u hu ku => k u hu (down ku hf)))
      ⟨k _ t hf,k _ (down t hf) .refl,.inl f⟩

lemma Together.flip (h : Together g x y) : Together g y x :=
  fun _ hp hy hx => (h _ hp hx hy).flip

lemma Together.same : Together g x x := fun _ _ _ _ => .refl

lemma Together.join (hxa : Together g x a) (hxb : Together g x b)
    (hya : Together g y a) (hyb : Together g y b) (hne : a ≠ b) :
    Together g x y := by
  intro P h hx hy
  by_cases ha : P a
  · exact (hxa _ h hx ha).join (hya _ h hy ha).flip
  have hb := h.keep ha hne.symm
  exact (hxb _ h hx hb).join (hyb _ h hy hb).flip

lemma bypass (hu : Together g u a) (hy : Together g y a) (hyu : y ≠ u)
    (e : Edge g u x ∨ Edge g x u) (k : Walk g (· ≠ u) x y) :
    Together g x a := by
  intro P h hx ha
  by_cases hp : P u
  · exact ReflTransGen.head ⟨hx,hp,e.symm⟩ (hu _ h hp ha)
  exact (k.relax (fun _ hv => h.keep hp hv)).join (hy _ h (h.keep hp hyu) ha)

variable [Fintype V]

noncomputable def around (g : DAG V) (a b : V) : Finset V := by
  classical
  exact univ.filter fun v => Together g v a ∧ Together g v b

@[simp] lemma mem_around : x ∈ around g a b ↔ Together g x a ∧ Together g x b := by
  classical
  simp [around]

lemma inside (hne : a ≠ b) (hx : x ∈ around g a b) (hy : y ∈ around g a b) :
    Together g x y :=
  (mem_around.mp hx).1.join (mem_around.mp hx).2 (mem_around.mp hy).1
    (mem_around.mp hy).2 hne

lemma border (hu : u ∈ around g a b) (hx : x ∉ around g a b)
    (e : Edge g u x ∨ Edge g x u) (hy : y ∈ around g a b) (hyu : y ≠ u) :
    ¬ Walk g (· ≠ u) x y := by
  intro k
  obtain ⟨ua,ub⟩ := mem_around.mp hu
  obtain ⟨ya,yb⟩ := mem_around.mp hy
  exact hx (mem_around.mpr ⟨bypass ua ya hyu e k,bypass ub yb hyu e k⟩)

end Proof

end AnchoredHybridsDraft
