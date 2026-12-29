module

public import ReflectiveLevel.Controls

set_option autoImplicit false

@[expose] public section

namespace ReflectiveLevel.Hard

open Finset Relation

open Sum

variable {V D X Y Z W : Type} {n b k : ℕ} {G : D → Bool → V}
    {U : Profile (Block V)} {d : V} {T : Profile (Label V D n)}
variable {C : Finset V} {H : Hit G C} {s : Bool × Bool}
    {x y : Mob V D} {i : Copy V} {e : Copy D}

def together (C : Finset V) (D : Type) (s : Bool × Bool) : Instructions C D :=
  (((s,fun _ => false),fun _ => true),fun _ => false)

def split_helper [DecidableEq V] (C : Finset V) (D : Type) (i : Copy V) : Instructions C D :=
  ((((false,true),fun _ => false),fun a => decide (a = i)),fun _ => true)

def split_edge [DecidableEq D] (C : Finset V) (e : Copy D) (s : Bool × Bool) (b : Bool) :
    Instructions C D :=
  (((s,fun _ => b),fun _ => true),fun a => decide (a = e))

lemma together_all : answer H d n (together C D s) x = supply d n s.1 s.2 := by
  cases x <;> rfl

lemma split_x [DecidableEq V] (ne : x ≠ inl i) :
    (answer H d n (split_helper C D i) x).1 = false := by
  rcases x with y|y
  · have a : y ≠ i := fun e => ne (congrArg inl e)
    simp [answer,link,split_helper,a,top_port]
  rfl

lemma split_y [DecidableEq V] :
    answer H d n (split_helper C D i) (inl i) = outside d n := by
  simp [answer,link,split_helper,supply]

lemma edge_rest [DecidableEq D] (ne : x ≠ inr e) (b : Bool) :
    answer H d n (split_edge C e s b) x = supply d n s.1 s.2 := by
  rcases x with y|y
  · rfl
  have a : y ≠ e := fun h => ne (congrArg inr h)
  simp [answer,link,split_edge,a]

lemma edge_chosen [DecidableEq D] (b : Bool) :
    answer H d n (split_edge C e s b) (inr e) = port d n (some (image b (H.pick e))) := by
  simp [answer,split_edge]

lemma access (H : Hit G C) (d : V) (n) (x : Mob V D) (z : Zone V) (ok : allowed G x z) :
    ∃ p, answer H d n p x = port d n z := by
  classical
  rcases ok with rfl|⟨b,rfl⟩
  · exact ⟨together C D (false,false),together_all⟩
  rcases x with i|e
  · exact ⟨((((false,false),fun _ => false),fun _ => false),fun _ => false),rfl⟩
  change ∃ p, answer H d n p (inr e) = port d n (some (endpoint G e b))
  rcases H.covers e b with h|h
  · rw [h]
    exact ⟨split_edge C e (false,false) e.1,edge_chosen _⟩
  rw [h]
  exact ⟨((((false,false),fun _ => false),fun _ => false),fun _ => false),rfl⟩

lemma settings_serve (H : Hit G C) (d : V) (U : Profile (Block V)) (n) :
    Serves G d U (settings H d n) := by
  classical
  refine ⟨fun _ _ => rfl,access H d n,?_,?_,?_⟩
  · intro x y t _
    refine ⟨together C D (false,true),?_⟩
    simp only [settings,Sum.elim_inl,Sum.elim_inr,together_all]
    exact branch rfl (by rw [top_fixed];exact Ne.symm Bool.false_ne_true)
  · rintro x (i|e) t ne
    · refine ⟨split_helper C D i,?_⟩
      simp only [settings,Sum.elim_inl,Sum.elim_inr,split_y]
      exact branch ((split_x ne).trans (top_fixed _ _).symm)
        (by rw [split_x ne];exact Bool.false_ne_true)
    rcases t with ⟨_|v,a⟩
    · refine ⟨split_edge C e (false,false) true,?_⟩
      simp only [settings,Sum.elim_inl,Sum.elim_inr,edge_rest ne,edge_chosen]
      exact by_side rfl rfl rfl (Ne.symm Bool.false_ne_true)
    refine ⟨split_edge C e (true,v.1) (!v.1),?_⟩
    simp only [settings,Sum.elim_inl,Sum.elim_inr,edge_rest ne,edge_chosen]
    exact by_bundle rfl rfl rfl rfl rfl (show v.1 ≠ !v.1 by cases v.1 <;> decide)
  rintro x y (i|e) p q
  · refine ⟨split_helper C D i,?_⟩
    simp only [settings,Sum.elim_inr,split_y]
    exact branch ((split_x p).trans (split_x q).symm) (by rw [split_x p];exact Bool.false_ne_true)
  refine ⟨split_edge C e (false,true) false,?_⟩
  simp only [settings,Sum.elim_inr,edge_rest p,edge_rest q,edge_chosen]
  exact branch rfl (Ne.symm Bool.false_ne_true)

end ReflectiveLevel.Hard
