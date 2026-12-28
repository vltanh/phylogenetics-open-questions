module

public import ReflectiveLevel.SelectNode

set_option autoImplicit false

@[expose] public section

namespace ReflectiveLevel.Hard

open Finset Relation

open Sum

variable {V X A B : Type} {E S : V → V → Prop} {P Q : V → Prop}
    {L : X → V} {ρ u v : V} {w : Bool → X} {T : Profile A} {k : ℕ}
variable {R : Node V X → Node V X → Prop} {x : X} {i j l : Option X}

lemma attach_forward (s : Sel E S) (L : X → V) (w : Bool → X) (b : Bool) :
    Sel (Attach E L (options L w)) (Attach S L (here L (w b))) := by
  constructor
  · rintro (i|_|a) (j|_|(_|y)) h <;> simp only [Attach,here,options] at *
    · exact s.sub h
    · exact ⟨b,h⟩
    assumption
  · rintro (i|_|a) (j|_|(_|y)) h <;> simp only [Attach,options] at h
    · obtain ⟨z,c⟩ := s.enter h
      exact ⟨inl z,c⟩
    · exact ⟨inl (L (w b)),rfl⟩
    · exact ⟨inl i,h⟩
    exact ⟨inr none,trivial⟩
  · rintro u (j|_|i) v h e
    · rcases u with a|_|a <;> rcases v with c|_|c <;> simp only [Attach] at *
      exact congrArg inl (s.one h e)
    · rcases u with a|_|a <;> rcases v with c|_|c <;> simp only [Attach,here] at *
      exact congrArg inl (h.trans e.symm)
    exact pin_new _ h e

lemma attach_reverse (s : Sel (Attach E L (options L w)) R) :
    ∃ b S, Sel E S ∧ R = Attach S L (here L (w b)) := by
  let S := fun u v => R (inl u) (inl v)
  have old : Sel E S := by
    refine ⟨fun u v e => s.sub (show R (inl u) (inl v) from e),?_,?_⟩
    · intro u v e
      obtain ⟨z,f⟩ := s.enter (show Attach E L (options L w) (inl u) (inl v) from e)
      rcases z with t|_|i
      · exact ⟨t,f⟩
      · exact False.elim (s.sub f)
      exact False.elim (s.sub f)
    exact fun _ _ _ a b => Sum.inl.inj (s.one a b)
  obtain ⟨z,d⟩ := s.enter
    (show Attach E L (options L w) (inl (L (w true))) (inr none) from ⟨true,rfl⟩)
  rcases z with t|_|i
  · obtain ⟨b,rfl⟩ := s.sub d
    refine ⟨b,S,old,?_⟩
    funext a c
    apply propext
    constructor
    · intro h
      have x := s.sub h
      rcases a with u|_|p <;> rcases c with v|_|(_|i) <;> simp only [Attach] at x ⊢
      · exact h
      · exact Sum.inl.inj (s.one h d)
      assumption
    intro h
    rcases c with v|_|i
    · rcases a with u|_|p <;> simp only [Attach] at h
      exact h
    · rcases a with u|_|p <;> simp only [Attach,here] at h
      subst u;exact d
    apply s.keeps _ (pin_new i)
    rcases a with u|_|p <;> cases i <;> simp only [Attach] at h ⊢ <;> assumption
  · exact False.elim (s.sub d)
  exact False.elim (s.sub d)

def collapse (L : X → V) (x : X) : Node V X → V
  | inl u => u
  | inr none => L x
  | inr (some i) => L (i.getD x)

lemma unfold_path (h : Path (Attach S L (here L x)) (inl u) (output i)) :
    Path S u (L (i.getD x)) := by
  apply path_map (f:=collapse L x) _ h
  rintro (u|_|a) (v|_|(_|j)) e <;> simp only [Attach,collapse,here] at *
  · exact .single e
  · subst u;exact .refl
  · subst u;exact .refl
  exact .refl

lemma fold_path (h : Path S u (L (i.getD x))) :
    Path (Attach S L (here L x)) (inl u) (output i) := by
  have a := prior_path (here L x) L h
  cases i with
  | none => exact .tail (.tail a (show Attach S L (here L x) _ (inr none) from rfl)) trivial
  | some v => exact .tail a rfl

lemma project_close [Fintype V] (s : Sel E S) (g : Real E ρ L) (w : Bool → X) (b : Bool)
    (h : Close (Attach S L (here L (w b))) (output i) (output j) (output l)) :
    Close S (L (i.getD (w b))) (L (j.getD (w b))) (L (l.getD (w b))) ∨ i = j := by
  obtain ⟨a,p,q,no⟩ := h
  have t' := attach_forward s L w b
  have eq {t j} (e : Path (Attach S L (here L (w b))) (output t) (output j)) : t = j :=
    by_contra fun ne => (gate_real g w).incomparable ne (path_sub t'.sub e)
  rcases a with u|_|t
  · exact .inl ⟨u,unfold_path p,unfold_path q,fun r => no (fold_path r)⟩
  · have only {i} (h : Path (Attach S L (here L (w b))) (inr none) (output i)) : none = i := by
      rcases h.cases_head with e|⟨v,r,e⟩
      · simp [output] at e
      have d : v = output none := out_none r (show Attach S L (here L (w b)) _ (output none) from trivial)
      exact eq (d ▸ e)
    exact .inr ((only p).symm.trans (only q))
  exact .inr ((eq p).symm.trans (eq q))

end ReflectiveLevel.Hard
