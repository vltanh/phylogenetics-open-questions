module

public import ReflectiveLevel.Assignments

set_option autoImplicit false

@[expose] public section

namespace ReflectiveLevel.Hard

open Finset Relation

open Sum

variable {V D X Y Z W : Type} {n b k : ℕ} {G : D → Bool → V}
    {U : Profile (Block V)} {d : V} {T : Profile (Label V D n)}
variable {J : Type} {F : J → Label V D n → Slot V n}
  {m y r : Mob V D} {x z : Fixed V n} {i j l : Label V D n}

abbrev ExactChoices (V D : Type) :=
  (Unit × (Mob V D → Bool)) × (Mob V D → Bool)

def places (G : D → Bool → V) (p : ExactChoices V D) (m : Mob V D) : Zone V :=
  if p.2 m then none else some (site G m (p.1.2 m))

def raw (G : D → Bool → V) (d : V) (n : ℕ) (p : ExactChoices V D) :=
  project (n:=n) d (places G p)

lemma fixed_ne (d : V) {x y : Fixed V n} (eq : fixed d x = fixed d y) : x = y :=
  Prod.ext (anchor_equal.mp eq).1 (Fin.castSucc_injective _ (anchor_equal.mp eq).2)

lemma raw_circuit [Fintype V] [Fintype D] (G : D → Bool → V) (d : V)
    (tree : ReflectCap U 0) (n) :
    Circuit (skeleton U n) (raw G d n) (2 * Fintype.card (Mob V D)) := by
  let inputs := fun (x : Mob V D) (b) => port d n (some (site G x b))
  let gates := fun (x : Mob V D) (b : Bool) => if b then inl (port d n none) else inr x
  have c := ((circuit_start (tree_skeleton tree n)).add inputs).add gates
  let pick : Label V D n → (Slot V n ⊕ Mob V D) ⊕ Mob V D :=
    Sum.elim (fun t => inl (inl (fixed d t))) inr
  have inj : Function.Injective pick := by
    rintro (a|a) (b|b) h <;> simp [pick] at *
    · exact fixed_ne d h
    exact h
  have eq (p : ExactChoices V D) (t) :
      raw G d n p t = layer (layer (fun (_ : Unit) x => x) inputs) gates p (pick t) := by
    rcases t with i|m
    · rfl
    cases h : p.2 m <;> simp [layer,raw,places,project,pick,gates,inputs,h]
  rw [Nat.two_mul]
  rw [Nat.zero_add] at c
  exact c.change pick inj (fun p => ⟨p,eq p⟩) (fun p => ⟨p,eq p⟩)

lemma top_port (d : V) (n) (z) : (port d n z).1 = false := by
  cases z <;> rfl

lemma top_fixed (d : V) (i : Fixed V n) : (fixed d i).1 = false := by
  rcases i with ⟨_|_,j⟩ <;> rfl

lemma landing (G : D → Bool → V) (p : ExactChoices V D) (m) :
    allowed G m (places G p m) := by
  unfold places
  split
  · exact .inl rfl
  exact .inr ⟨_,rfl⟩

lemma raw_serves (G : D → Bool → V) (d : V) (U : Profile (Block V)) (n) :
    Serves G d U (raw G d n) := by
  classical
  refine ⟨fun _ _ => rfl,?_,?_,?_,?_⟩
  · rintro m z (rfl|⟨b,rfl⟩)
    · exact ⟨(((),fun _ => false),fun _ => true),rfl⟩
    exact ⟨(((),fun _ => b),fun _ => false),rfl⟩
  · rintro x y ⟨z,i⟩ _
    cases z with
    | none => exact ⟨(((),fun _ => false),fun _ => false),by_side rfl rfl rfl Bool.false_ne_true⟩
    | some v => exact ⟨(((),fun _ => false),fun _ => true),by_side rfl rfl rfl (Ne.symm Bool.false_ne_true)⟩
  · rintro x y ⟨z,i⟩ ne
    cases z with
    | none =>
      refine ⟨(((),fun _ => false),fun a => decide (a = x)),?_⟩
      simp only [raw,project,places,ne.symm,decide_true,ite_true,decide_false]
      exact by_side rfl rfl rfl (Ne.symm Bool.false_ne_true)
    | some v =>
      refine ⟨(((),fun _ => false),fun a => decide (a = y)),?_⟩
      simp only [raw,project,places,ne,decide_true,ite_true,decide_false]
      exact by_side rfl rfl rfl Bool.false_ne_true
  intro x y z l r
  refine ⟨(((),fun _ => false),fun a => decide (a = z)),?_⟩
  simp only [raw,project,places,l,r,decide_true,ite_true,decide_false]
  exact by_side rfl rfl rfl Bool.false_ne_true

lemma input_reflects [Fintype V] [Fintype D] (G : D → Bool → V) (d : V)
    (tree : ReflectCap U 0) (n) :
    ReflectCap (Input G d U n) (2 * Fintype.card (Mob V D)) :=
  (raw_serves G d U n).exact tree (raw_circuit G d tree n)
    (fun p => ⟨places G p,landing G p,rfl⟩)

end ReflectiveLevel.Hard
