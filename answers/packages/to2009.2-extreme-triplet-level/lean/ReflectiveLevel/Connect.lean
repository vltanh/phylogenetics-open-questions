module

public import ReflectiveLevel.Frame

set_option autoImplicit false

@[expose] public section

namespace ReflectiveLevel

open Finset Relation

variable {V X Y : Type} {E F R S : V → V → Prop} {a b c x y z u v w ρ : V}
    {L : X → V} {T : Profile X} {k r s : ℕ} {N : Network X s}
variable {W : Type} {D H : W → W → Prop} {σ i j : W}

open Sum

variable {a' : V ⊕ W}

def Connect (E : V → V → Prop) (D : W → W → Prop) (x : V) (σ : W) :
    V ⊕ W → V ⊕ W → Prop
  | inl u, inl v => E u v
  | inr u, inr v => D u v
  | inl u, inr v => u = x ∧ v = σ
  | inr _, inl _ => False

lemma path_right (p : Path (Connect E D x σ) (inr i) a') : ∃ v, a' = inr v ∧ Path D i v := by
  induction p with
  | refl => exact ⟨i,rfl,.refl⟩
  | @tail u v _ e ih =>
    obtain ⟨z,rfl,t⟩ := ih
    cases v with
    | inl => exact False.elim e
    | inr v => exact ⟨v,rfl,.tail t e⟩

lemma path_left (p : Path (Connect E D x σ) a' (inl a)) : ∃ v, a' = inl v ∧ Path E v a := by
  induction p using ReflTransGen.head_induction_on with
  | refl => exact ⟨a,rfl,.refl⟩
  | @head u v e _ ih =>
    obtain ⟨z,rfl,t⟩ := ih
    cases u with
    | inr => exact False.elim e
    | inl u => exact ⟨u,rfl,.head e t⟩

@[simp] lemma path_ll : Path (Connect E D x σ) (inl a) (inl b) ↔ Path E a b := by
  refine ⟨fun p => ?_,path_map (fun _ _ e => .single e)⟩
  obtain ⟨z,eq,t⟩ := path_left p
  exact (inl.inj eq).symm ▸ t

@[simp] lemma path_rr : Path (Connect E D x σ) (inr i) (inr j) ↔ Path D i j := by
  refine ⟨fun p => ?_,path_map (fun _ _ e => .single e)⟩
  obtain ⟨z,eq,t⟩ := path_right p
  exact (inr.inj eq).symm ▸ t

@[simp] lemma path_rl : ¬ Path (Connect E D x σ) (inr i) (inl b) := by
  intro p
  obtain ⟨z,e,_⟩ := path_left p
  contradiction

lemma path_lr : Path (Connect E D x σ) (inl u) (inr i) ↔ Path E u x ∧ Path D σ i := by
  constructor
  · intro p
    have aux {a'} (t : Path (Connect E D x σ) (inl u) a') :
        ∀ j, a' = inr j → Path E u x ∧ Path D σ j := by
      induction t with
      | refl => intro j e;contradiction
      | @tail a b h e ih =>
        rintro j rfl
        cases a with
        | inl a =>
          obtain ⟨rfl,rfl⟩ := e
          exact ⟨path_ll.mp h,.refl⟩
        | inr a =>
          obtain ⟨z,q⟩ := ih a rfl
          exact ⟨z,.tail q e⟩
    exact aux p i rfl
  rintro ⟨p,q⟩
  exact (path_ll.mpr p).trans (.head (show Connect E D x σ (inl x) (inr σ) from ⟨rfl,rfl⟩)
    (path_rr.mpr q))

lemma connect_free (g : Free E) (d : Free D) : Free (Connect E D x σ) := by
  suffices ∀ a b, Connect E D x σ a b → Path (Connect E D x σ) b a → False by
    intro v p
    have split {u v} (h : TransGen (Connect E D x σ) u v) :
        ∃ w, Path (Connect E D x σ) u w ∧ Connect E D x σ w v := by
      cases h with
      | single e => exact ⟨_,.refl,e⟩
      | tail a e => exact ⟨_,a.to_reflTransGen,e⟩
    obtain ⟨w,t,e⟩ := split p
    exact this _ _ e t
  rintro (a|a) (b|b) e p
  · exact dag_edge g e (path_ll.mp p)
  · exact path_rl p
  · exact False.elim e
  exact dag_edge d e (path_rr.mp p)

lemma connect_sel (s : Sel E S) (t : Sel D H) (d : Frame D σ) :
    Sel (Connect E D x σ) (Connect S H x σ) := by
  refine ⟨?_,?_,?_⟩
  · rintro (a|a) (b|b) e
    · exact s.sub e
    · exact e
    · exact False.elim e
    exact t.sub e
  · rintro (a|a) (b|b) e
    · obtain ⟨u,h⟩ := s.enter e
      exact ⟨inl u,h⟩
    · exact ⟨inl a,e⟩
    · exact False.elim e
    obtain ⟨v,h⟩ := t.enter e
    exact ⟨inr v,h⟩
  rintro (a|a) (b|b) (c|c) p q <;> simp only [Connect] at *
  · exact congrArg inl (s.one p q)
  · exact congrArg inl (p.1.trans q.1.symm)
  · exact (no_root d (p.2 ▸ t.sub q)).elim
  · exact (no_root d (q.2 ▸ t.sub p)).elim
  exact congrArg inr (t.one p q)

lemma left_join (v : V) : Join (Connect E D x σ) (inl v) ↔ Join E v := by
  constructor
  · intro j h
    apply j
    rintro (u|u) (w|w) p q <;> simp only [Inp,Connect] at *
    · exact congrArg inl (h p q)
  exact fun j t => j (fun u w p q => inl.inj (t (u:=inl u) (v:=inl w) p q))

lemma right_join (g : Frame D σ) (v : W) :
    Join (Connect E D x σ) (inr v) ↔ Join D v := by
  constructor
  · intro j h
    apply j
    rintro (u|u) (w|w) p q <;> simp only [Inp,Connect] at *
    · exact congrArg inl (p.1.trans q.1.symm)
    · exact (no_root g (p.2 ▸ q)).elim
    · exact (no_root g (q.2 ▸ p)).elim
    exact congrArg inr (h p q)
  exact fun j t => j (fun u w p q => inr.inj (t (u:=inr u) (v:=inr w) p q))

lemma connect_frame (g : Frame E ρ) (d : Frame D σ)
    (p : Path E ρ x) (sink : ∀ a, ¬ E x a) :
    Frame (Connect E D x σ) (inl ρ) := by
  refine ⟨connect_free g.dag d.dag,?_,?_,?_,?_⟩
  · rintro (u|u) (v|v) e
    · exact path_ll.mpr (g.start e)
    · exact path_ll.mpr ((show u = x from e.1).symm ▸ p)
    · exact False.elim e
    exact path_lr.mpr ⟨p,d.start e⟩
  · rintro (a|a)
    · rintro (u|u) (v|v) (w|w) t z r ne <;> simp only [Inp,Connect,Sum.inl.injEq] at *
      exact g.pin _ t z r (fun e => ne (congrArg inl e))
    by_cases eq : a = σ
    · subst a
      have n : One (Inp (Connect E D x σ) (inr σ)) := by
        by_contra h
        exact (right_join d _ |>.mp h) (fun _ _ e => (no_root d e).elim)
      exact fun _ _ _ e f _ ne => (ne (n e f)).elim
    rintro (u|u) (v|v) (w|w) t z r ne <;>
      simp only [Inp,Connect,eq,and_false,Sum.inr.injEq] at *
    exact d.pin _ t z r (fun e => ne (congrArg inr e))
  · rintro (a|a)
    · by_cases eq : a = x
      · subst a
        have n : One (Connect E D x σ (inl x)) := by
          rintro (u|u) (v|v) t z <;> simp only [Connect] at *
          · exact (sink _ t).elim
          · exact (sink _ t).elim
          · exact (sink _ z).elim
          exact congrArg inr (t.2.trans z.2.symm)
        exact fun _ _ _ e f _ ne => (ne (n e f)).elim
      rintro (u|u) (v|v) (w|w) t z r ne <;>
        simp only [Connect,eq,false_and,Sum.inl.injEq] at *
      exact g.pout _ t z r (fun e => ne (congrArg inl e))
    rintro (u|u) (v|v) (w|w) t z r ne <;> simp only [Connect,Sum.inr.injEq] at *
    exact d.pout _ t z r (fun e => ne (congrArg inr e))
  rintro (a|a) h
  · have one := g.thin (left_join _ |>.mp h)
    rintro (u|u) (v|v) t z <;> simp only [Connect] at *
    · exact congrArg inl (one t z)
    · exact (sink _ (z.1 ▸ t)).elim
    · exact (sink _ (t.1 ▸ z)).elim
    exact congrArg inr (t.2.trans z.2.symm)
  have one := d.thin ((right_join d _).mp h)
  rintro (u|u) (v|v) t z <;> simp only [Connect] at *
  exact congrArg inr (one t z)

end ReflectiveLevel
