module

public import ReflectiveLevel.ExactPlacement

set_option autoImplicit false

@[expose] public section

namespace ReflectiveLevel.Hard

open Finset Relation

open Sum

variable {V D X Y Z W : Type} {n b k : ℕ} {G : D → Bool → V}
    {U : Profile (Block V)} {d : V} {T : Profile (Label V D n)}

abbrev Bucket (C : Finset V) := Fin 4 × ↥C

def image {C : Finset V} (b : Bool) (v : Bucket C) : Copy V := (b, v.1, v.2.val)

structure Hit (G : D → Bool → V) (C : Finset V) where
  pick : Copy D → Bucket C
  other : Copy D → Copy V
  covers : ∀ e b, endpoint G e b = image e.1 (pick e) ∨ endpoint G e b = other e

lemma design {C : Finset V} (h : Cover G C) : Nonempty (Hit G C) := by
  choose σ ok using h
  refine ⟨⟨fun e => (e.2.1, ⟨G e.2.2 (σ e.2.2),ok _⟩),
    fun e => endpoint G e (!(σ e.2.2)),?_⟩⟩
  intro e b
  by_cases eq : b = σ e.2.2
  · subst b;exact .inl rfl
  right
  have r : b = !(σ e.2.2) := by cases b <;> cases t : σ e.2.2 <;> simp_all
  exact congrArg _ r

def outside (d : V) (n : ℕ) : Slot V n := (true,false,false,(0,d),Fin.last n)

def supply (d : V) (n : ℕ) (h a : Bool) :=
  if h then port d n (some (a,0,d)) else if a then outside d n else port d n none

def community (d : V) (n : ℕ) (p : Bool × Bool) : Slot V n ⊕ Unit → Slot V n :=
  Sum.elim id (fun _ => supply d n p.1 p.2)

lemma common_circuit [Fintype V] (tree : ReflectCap U 0) (n) (d : V) :
    Circuit (skeleton U n) (community d n) 3 := by
  let g := supply d n
  let v := fun (_ : Unit) (b : Bool) => (inr b : Slot V n ⊕ Bool)
  have c := ((circuit_start (tree_skeleton tree n)).add g).add v
  rw [Fintype.card_bool,Fintype.card_unit] at c
  let m : Slot V n ⊕ Unit → (Slot V n ⊕ Bool) ⊕ Unit := Sum.elim (fun x => inl (inl x)) inr
  have inj : Function.Injective m := by
    rintro (x|x) (y|y) h <;> simp [m] at *
    assumption
  refine c.change m inj ?_ ?_
  · rintro ⟨a,b⟩
    exact ⟨(((),fun _ => b),fun _ => a),by rintro (_|_) <;> rfl⟩
  intro p
  exact ⟨(p.2 (),p.1.2 (p.2 ())),by rintro (_|⟨⟩) <;> rfl⟩

variable {C : Finset V} {H : Hit G C}

abbrev Instructions (C : Finset V) (D : Type) :=
  (((Bool × Bool) × (Bucket C → Bool)) × (Copy V → Bool)) × (Copy D → Bool)

def link (d : V) (n : ℕ) (p : Instructions C D) (y : Copy V) :=
  if p.1.2 y then supply d n p.1.1.1.1 p.1.1.1.2 else port d n (some y)

def answer (H : Hit G C) (d : V) (n : ℕ) (p : Instructions C D) : Mob V D → Slot V n
  | inl y => link d n p y
  | inr e => if p.2 e then port d n (some (image (p.1.1.2 (H.pick e)) (H.pick e)))
    else link d n p (H.other e)

def settings (H : Hit G C) (d : V) (n : ℕ) (p : Instructions C D) : Label V D n → Slot V n :=
  Sum.elim (fixed d) (answer H d n p)

lemma controls [Fintype V] [Fintype D] (tree : ReflectCap U 0) (H : Hit G C) (n) (d : V) :
    Circuit (skeleton U n) (settings H d n) (Fintype.card (Mob V D) + 4 * C.card + 3) := by
  let g := fun (u : Bucket C) (b : Bool) =>
    (inl (port d n (some (image b u))) : Slot V n ⊕ Unit)
  let v := fun (y : Copy V) (b : Bool) =>
    (inl (if b then inr () else inl (port d n (some y))) : (Slot V n ⊕ Unit) ⊕ Bucket C)
  let z := fun (e : Copy D) (b : Bool) =>
    ((if b then inl (inr (H.pick e)) else inr (H.other e)) :
      ((Slot V n ⊕ Unit) ⊕ Bucket C) ⊕ Copy V)
  have c := (((common_circuit tree n d).add g).add v).add z
  have eq : 3 + Fintype.card (Bucket C) + Fintype.card (Copy V) + Fintype.card (Copy D) =
      Fintype.card (Mob V D) + 4 * C.card + 3 := by
    simp only [Bucket,Mob,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,Fintype.card_coe]
    omega
  rw [eq] at c
  let m : Label V D n → (((Slot V n ⊕ Unit) ⊕ Bucket C) ⊕ Copy V) ⊕ Copy D :=
    Sum.elim (fun t => inl (inl (inl (inl (fixed d t))))) (Sum.elim (fun y => inl (inr y)) inr)
  have inj : Function.Injective m := by
    rintro (x|x|x) (y|y|y) h <;> simp [m] at *
    · exact fixed_ne d h
    all_goals assumption
  have same (p : Instructions C D) (x) :
      settings H d n p x = layer (layer (layer (community d n) g) v) z p (m x) := by
    rcases x with a|a|e
    · rfl
    · cases h : p.1.2 a <;> simp [settings,answer,link,m,layer,v,community,h]
    cases f : p.2 e <;> cases h : p.1.2 (H.other e) <;>
      simp [settings,answer,link,m,layer,z,g,v,community,h,f]
  exact c.change m inj (fun p => ⟨p,same p⟩) (fun p => ⟨p,same p⟩)

end ReflectiveLevel.Hard
