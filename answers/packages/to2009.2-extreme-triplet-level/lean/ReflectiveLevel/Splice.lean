module

public import ReflectiveLevel.Spine
public import ReflectiveLevel.Index

set_option autoImplicit false

@[expose] public section

namespace ReflectiveLevel

open Finset Relation

variable {V X : Type} {E F R S : V → V → Prop} {a b c x y z u v w ρ : V}
    {L : X → V} {T : Profile X} {k r s : ℕ} {N : Network X s}
open Sum

def Splice (E : V → V → Prop) (x : V) : V ⊕ Bool → V ⊕ Bool → Prop
  | inl u, inl v => E u v ∧ v ≠ x
  | inl u, inr b => E u x ∧ b = false
  | inr b, inl v => b = false ∧ v = x
  | inr b, inr c => b = false ∧ c = true

def forget (x : V) : V ⊕ Bool → V
  | inl v => v
  | inr _ => x

noncomputable def entry (x v : V) : V ⊕ Bool := by
  classical
  exact if v = x then inr false else inl v

lemma entry_case (x u : V) : (u = x ∧ entry x u = inr false) ∨ (u ≠ x ∧ entry x u = inl u) := by
  unfold entry
  split
  next e => exact .inl ⟨e,rfl⟩
  next e => exact .inr ⟨e,rfl⟩

lemma forget_entry (x u : V) : forget x (entry x u) = u := by
  rcases entry_case x u with ⟨rfl,t⟩|⟨_,t⟩ <;> rw [t] <;> rfl

lemma entry_old (E : V → V → Prop) (x u : V) : Path (Splice E x) (entry x u) (inl u) := by
  rcases entry_case x u with ⟨rfl,t⟩|⟨_,t⟩ <;> rw [t]
  · exact .single ⟨rfl,rfl⟩

lemma entry_edge (x : V) (e : E u v) : Splice E x (inl u) (entry x v) := by
  rcases entry_case x v with ⟨rfl,t⟩|⟨ne,t⟩ <;> rw [t]
  · exact ⟨e,rfl⟩
  exact ⟨e,ne⟩

lemma old_lift (x : V) (p : Path E u v) : Path (Splice E x) (inl u) (inl v) :=
  path_map (fun _ _ e => .head (entry_edge _ e) (entry_old _ _ _)) p

lemma lift_entry (x : V) (p : Path E u v) : Path (Splice E x) (entry x u) (entry x v) :=
  path_map (fun _ _ e => (entry_old _ _ _).tail (entry_edge _ e)) p

lemma split_lift (p : Path E u x) : Path (Splice E x) (entry x u) (inr false) := by
  have eq := (entry_case x x).resolve_right (fun e => e.1 rfl)
  exact eq.2 ▸ lift_entry _ p

lemma spliced_back {i j} (p : Path (Splice E x) i j) : Path E (forget x i) (forget x j) := by
  apply path_map _ p
  rintro (u|u) (v|v) e
  · exact .single e.1
  · exact .single e.1
  · rw [show v = x from e.2];exact .refl
  exact .refl

noncomputable def height [Fintype V] (E : V → V → Prop) (x : V) : V ⊕ Bool → ℕ
  | inl v => 2 * depth E v + 1
  | inr b => 2 * depth E x + b.toNat

lemma splice_free [Fintype V] (d : Free E) (x : V) : Free (Splice E x) := by
  apply increasing_free (height E x)
  rintro (u|u) (v|v) e <;> simp only [height,Splice] at *
  · have := depth_inc d e.1;omega
  · have := depth_inc d e.1;omega
  · rw [e.1,e.2];simp
  rw [e.1,e.2];simp

lemma splice_in (x v : V) :
    (One (Inp E v) → One (Inp (Splice E x) (inl v))) ∧
    (Two (Inp E v) → Two (Inp (Splice E x) (inl v))) := by
  by_cases eq : v = x
  · subst v
    have h : One (Inp (Splice E x) (inl x)) := by
      rintro (i|i) (j|j) e f <;> simp only [Inp,Splice,ne_eq,not_true_eq_false,and_false] at *
      exact congrArg inr (e.1.trans f.1.symm)
    exact ⟨fun _ => h,fun _ => one_two h⟩
  refine ⟨?_,?_⟩
  · rintro h (i|i) (j|j) e f <;> simp only [Inp,Splice,eq,and_false] at *
    exact congrArg inl (h e.1 f.1)
  rintro h (i|i) (j|j) (l|l) e f t ne <;> simp only [Inp,Splice,eq,and_false] at *
  exact (h e.1 f.1 t.1 (fun q => ne (congrArg inl q))).imp (congrArg inl) (congrArg inl)

lemma splice_pin (one : One (Inp E x)) (b : Bool) : One (Inp (Splice E x) (inr b)) := by
  rintro (u|u) (v|v) p q <;> simp only [Inp,Splice] at *
  · exact congrArg inl (one p.1 q.1)
  · exact (Bool.false_ne_true (p.2.symm.trans q.2)).elim
  · exact (Bool.false_ne_true (q.2.symm.trans p.2)).elim
  exact congrArg inr (p.1.trans q.1.symm)

lemma old_edge {i : V ⊕ Bool} (e : Splice E x (inl u) i) :
    E u (forget x i) ∧ i = entry x (forget x i) := by
  cases i with
  | inl v => exact ⟨e.1,((entry_case _ _).resolve_left (fun t => e.2 t.1)).2.symm⟩
  | inr b =>
    obtain ⟨q,rfl⟩ := e
    exact ⟨q,((entry_case x x).resolve_right (fun t => t.1 rfl)).2.symm⟩

lemma splice_out (x v : V) :
    (One (E v) → One (Splice E x (inl v))) ∧
    (Two (E v) → Two (Splice E x (inl v))) := by
  have aux {i j} (e : Splice E x (inl v) i) (f : Splice E x (inl v) j)
      (t : forget x i = forget x j) : i = j :=
    (old_edge e).2.trans ((congrArg (entry x) t).trans (old_edge f).2.symm)
  refine ⟨fun h _ _ p q => aux p q (h (old_edge p).1 (old_edge q).1),?_⟩
  intro h i j l p q r ne
  exact (h (old_edge p).1 (old_edge q).1 (old_edge r).1 (fun t => ne (aux p q t))).imp
    (aux r p) (aux r q)

lemma mass_splice [Fintype V] (one : One (Inp E x)) : mass (Splice E x) ≤ mass E := by
  classical
  refine le_trans (card_le_card ?_) (card_image_le (s:=joins E) (f:=inl))
  rintro (v|b) t
  · exact mem_image.mpr ⟨v,mem_joins.mpr (fun h => mem_joins.mp t ((splice_in x v).1 h)),rfl⟩
  exact (mem_joins.mp t (splice_pin one b)).elim

lemma frame_splice [Fintype V] (g : Frame E ρ) (one : One (Inp E x)) (q : Path E ρ x) :
    Frame (Splice E x) (entry x ρ) := by
  refine ⟨splice_free g.dag _,?_,?_,?_,?_⟩
  · rintro (u|b) v e
    · exact (entry_old _ _ _).trans (old_lift _ (g.start (old_edge e).1))
    have eq : b = false := by cases v <;> exact e.1
    rw [eq]
    exact split_lift q
  · rintro (v|b)
    · exact (splice_in x v).2 (g.pin v)
    exact one_two (splice_pin one b)
  · rintro (v|b)
    · exact (splice_out x v).2 (g.pout v)
    refine pair_two (inl x) (inr true) ?_
    rintro (y|c) e
    · exact .inl (congrArg inl e.2)
    exact .inr (congrArg inr e.2)
  rintro (v|b) h
  · exact (splice_out x v).1 (g.thin (fun t => h ((splice_in _ _).1 t)))
  exact (h (splice_pin one b)).elim

lemma select_splice (s : Sel E S) (x : V) : Sel (Splice E x) (Splice S x) := by
  refine ⟨?_,?_,?_⟩
  · rintro (u|b) (v|c) e
    · exact ⟨s.sub e.1,e.2⟩
    · exact ⟨s.sub e.1,e.2⟩
    · exact e
    exact e
  · rintro (u|b) (v|c) e
    · obtain ⟨a,t⟩ := s.enter e.1
      exact ⟨inl a,t,e.2⟩
    · obtain ⟨a,t⟩ := s.enter e.1
      exact ⟨inl a,t,e.2⟩
    · exact ⟨inr b,e⟩
    exact ⟨inr b,e⟩
  rintro a (v|b) w e t
  · exact (splice_in _ _).1 (fun _ _ p q => s.one p q) e t
  exact splice_pin (fun _ _ p q => s.one p q) b e t

lemma old_close (x : V) (p : Close E a b c) :
    Close (Splice E x) (inl a) (inl b) (inl c) := by
  obtain ⟨u,f,g,h⟩ := p
  exact ⟨inl u,old_lift x f,old_lift x g,fun q => h (spliced_back q)⟩

lemma sibling_close (p : Path E u x) (q : Path E u v) (h : ¬ Path E u w) :
    Close (Splice E x) (inr true) (inl v) (inl w) := by
  refine ⟨entry x u,.tail (split_lift p) ⟨rfl,rfl⟩,(entry_old E x u).trans (old_lift x q),?_⟩
  intro t
  have back := spliced_back t
  rw [forget_entry] at back
  exact h back

lemma outside_close (p : Close E a b c) (e : E x c) :
    Close (Splice E x) (inl a) (inl b) (inr true) := by
  obtain ⟨u,f,g,h⟩ := p
  exact ⟨inl u,old_lift x f,old_lift x g,fun t => h ((spliced_back t).tail e)⟩

lemma pair_close (e : E x a) (q : ¬ Path E x b) :
    Close (Splice E x) (inr true) (inl a) (inl b) := by
  refine ⟨inr false,.single ⟨rfl,rfl⟩,.head (show Splice E x (inr false) (inl x)
    from ⟨rfl,rfl⟩) (old_lift _ (.single e)),fun p => q (spliced_back p)⟩

lemma lower_close [Fintype V] (d : Free E) (e : E x a) (q : Path E x b) :
    Close (Splice E x) (inl a) (inl b) (inr true) := by
  refine ⟨inl x,old_lift _ (.single e),old_lift _ q,?_⟩
  intro t
  rcases t.cases_tail with eq|⟨v,p,r⟩
  · contradiction
  cases v with
  | inl v => exact (Bool.false_ne_true r.2.symm).elim
  | inr b =>
    obtain ⟨rfl,_⟩ := r
    exact dag_edge (splice_free d x) (show Splice E x (inr false) (inl x) from ⟨rfl,rfl⟩) p

end ReflectiveLevel
