module

public import HybridBudget.Patch

set_option autoImplicit false

@[expose] public section

namespace HybridBudget

open Finset Relation

variable {V : Type} {E F R S : V → V → Prop} {a b c x y z u v w ρ : V}
    {L : ℕ → V} {X Y : Finset ℕ} {T : Table} {k r : ℕ} {t : Triplet}

namespace Share
open Sum Cell

variable {D : Bool → V} {P : V → Prop} {F : Bool → Bool → Prop}
    {H : Prop} {K : Bool → Prop} {e : V ⊕ Cell}

def ink (F : Bool → Bool → Prop) (H : Prop) (K : Bool → Prop) : Cell → Prop
  | fork i b => F i b
  | gate => H
  | hub => H
  | sel i => K i
  | tip i p => if p = 0 then F i false else if p = 1 then F i true else K i

def paint (P : V → Prop) (F : Bool → Bool → Prop) (H : Prop) (K : Bool → Prop) :
    V ⊕ Cell → Prop := Sum.elim P (ink F H K)

lemma decorate (start : paint P F H K e)
    (base : ∀ v, inl v ≠ e → (P v ∨ ∃ a, E a v) → ∃ a, E a v ∧ (P a ↔ P v))
    (sides : ∀ i b, inr (fork i b) ≠ e → (P (D i) ↔ F i b))
    (gate_choice : ∃ i, F i true ↔ H) (ends : ∀ i, (F i false ↔ K i) ∨ (H ↔ K i)) :
    Marker (Patch E D) e (paint P F H K) := by
  refine ⟨start,?_⟩
  rintro (v|v) ne inp
  · have p : P v ∨ ∃ a, E a v := by
      rcases inp with p|⟨a,q⟩
      · exact .inl p
      cases a with
      | inl a => exact .inr ⟨a,q⟩
      | inr => exact False.elim q
    obtain ⟨a,b,c⟩ := base v ne p
    exact ⟨inl a,b,c⟩
  cases v with
  | fork i b => exact ⟨inl (D i),rfl,sides i b ne⟩
  | gate =>
    obtain ⟨i,g⟩ := gate_choice
    exact ⟨inr (fork i true),by cases i <;> simp [Patch],g⟩
  | hub => exact ⟨inr gate,rfl,Iff.rfl⟩
  | sel i =>
    rcases ends i with l|r
    · exact ⟨inr (fork i false),.inl rfl,l⟩
    exact ⟨inr hub,.inr rfl,r⟩
  | tip i p =>
    refine ⟨inr (branch i p),rfl,?_⟩
    rcases branch_class i p with ⟨rfl,q⟩|⟨rfl,q⟩|⟨rfl,q⟩ <;> rw [q] <;>
      simp [paint,ink]

def regular (D : Bool → V) (u : V) (E : V → V → Prop) : V ⊕ Cell → Prop :=
  paint (Path E u) (fun i _ => Path E u (D i)) (Path E u (D false)) (fun i => Path E u (D i))

lemma standard (D : Bool → V) (u : V) (E : V → V → Prop) :
    Marker (Patch E D) (inl u) (regular D u E) := by
  exact decorate (show Path E u u from .refl)
    (fun v ne => (clade_marker E u).step _ (fun q => ne (congrArg inl q)))
    (fun _ _ _ => Iff.rfl) ⟨false,Iff.rfl⟩ (fun _ => .inl Iff.rfl)

lemma standard_tip (D : Bool → V) (u : V) (E : V → V → Prop) (i : Bool) (p : Fin 3) :
    regular D u E (inr (tip i p)) ↔ Path E u (D i) := by
  simp [regular,paint,ink]

lemma internal_cases (E : V → V → Prop) (D : Bool → V)
    (separate : ∀ i j, Path E (D i) (D j) ↔ i = j) (i : Bool) (r : Fin 3) :
    ∃ e Q, Marker (Patch E D) e Q ∧ ∀ p, Q (inr (tip i p)) ↔ p ≠ r := by
  have off {e : V ⊕ Cell} : ∀ v, inl v ≠ e →
      (False ∨ ∃ a, E a v) → ∃ a, E a v ∧ (False ↔ False) := by
    rintro v _ (h|⟨a,q⟩)
    · exact h.elim
    exact ⟨a,q,Iff.rfl⟩
  by_cases z : r = 0
  · subst r
    let F := fun j b => j = i ∧ b = true
    let K := fun j => j = i
    refine ⟨inr (fork i true),paint (fun _ => False) F True K,?_,?_⟩
    · refine decorate ⟨rfl,rfl⟩ off ?_ ⟨i,by simp [F]⟩ ?_
      · intro j b ne
        exact ⟨False.elim,by rintro ⟨rfl,rfl⟩;exact ne rfl⟩
      intro j
      by_cases e : j = i <;> simp [F,K,e]
    intro p
    simp [paint,ink,F,K]
  by_cases o : r = 1
  · subst r
    let F := fun j b => j = i ∧ b = false
    let K := fun j => j = i
    refine ⟨inr (fork i false),paint (fun _ => False) F False K,?_,?_⟩
    · refine decorate ⟨rfl,rfl⟩ off ?_ ⟨i,by simp [F]⟩ (fun _ => .inl (by simp [F,K]))
      intro j b ne
      exact ⟨False.elim,by rintro ⟨rfl,rfl⟩;exact ne rfl⟩
    intro p
    simp [paint,ink,F,K]
    omega
  have t : r = 2 := by omega
  subst r
  let F := fun j (_ : Bool) => Path E (D i) (D j)
  refine ⟨inl (D i),paint (Path E (D i)) F False (fun _ => False),?_,?_⟩
  · refine decorate (show Path E (D i) (D i) from .refl)
      (fun v ne => (clade_marker E (D i)).step _ (fun q => ne (congrArg inl q)))
      (fun _ _ _ => Iff.rfl) ⟨!i,?_⟩ (fun _ => .inr Iff.rfl)
    simp [F,separate]
  intro p
  simp [paint,ink,F,separate]
  omega

end Share

end HybridBudget
