module

public import SparseMasn.Restore

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace SparseMasn

variable {n v w : ℕ} {N : Network n v}

namespace Network

variable {a b c h g x y s t : Fin v} {l m r q : List (Fin v)}

variable {p p' : Fin v → Fin v} {A B : Set (Fin v)} {T U : Tree n}
    {k : Finset (Fin n)} {i j : Fin n} {z : Fin v} {τ : Option (Fin v)}

variable {u i₁ i₂ : State v}


theorem literal_iff : N.states.literal u = some i ↔ N.Live u ∧ N.label u.1 = some i := by
  simp only [states]
  split <;> simp_all

theorem move_iff : N.states.Edge u i₁ ↔ N.Move u i₁ := by
  simp [states,Grammar.Edge]

theorem pair_iff : (i₁,i₂) ∈ N.states.join u ↔ N.Pair u i₁ i₂ := by simp [states]

theorem Live.full : N.Live (x,false) := ⟨none,.inl ⟨rfl,rfl⟩⟩

theorem Live.trim (t : N.ArmTarget x h) : N.Live (x,true) := ⟨_,.inr ⟨_,rfl,t,rfl⟩⟩

theorem Live.cases (k : N.Live u) : u.2 = false ∨ ∃ h, u.2 = true ∧ N.ArmTarget u.1 h := by
  rcases k with ⟨_,⟨e,_⟩|⟨h,t⟩⟩
  · exact .inl e
  · exact .inr ⟨h,t.1,t.2.1⟩

theorem Pair.swap (p : N.Pair u i₁ i₂) : N.Pair u i₂ i₁ :=
  ⟨p.2.1,p.1,Ne.symm p.2.2.1,p.2.2.2.symm⟩

theorem area_full (k : u.2 = false) : y ∈ N.area u ↔ N.Below u.1 y := by
  simp [area,k]

variable (d : N.Valid) (lev : N.BlockLevelOne)

include d lev

theorem ArmTarget.before (p : N.ArmTarget x h) : ¬N.Below h x := by
  intro e
  exact p.regular d lev ((anti d e p.below) ▸ p.1)

theorem area_self (u : State v) : u.1 ∈ N.area u :=
  ⟨.refl _,fun _ _ k => k.before d lev⟩

theorem area_trim (t : u.2 = true) (k : N.ArmTarget u.1 h) :
    y ∈ N.area u ↔ N.Below u.1 y ∧ ¬N.Below h y := by
  exact ⟨fun s => ⟨s.1,s.2 t _ k⟩,
    fun s => ⟨s.1,fun _ _ p => (k.unique d lev p) ▸ s.2⟩⟩

theorem legal_trace (k : N.Legal u τ) (tr : N.Trace p u.1 T A) :
    Avoids τ A ↔ A ⊆ N.area u := by
  rcases k with ⟨e,rfl⟩|⟨h,t,ha,rfl⟩
  · exact ⟨fun _ _ hy => (area_full e).mpr (tr.reaches hy), fun _ _ _ => by simp⟩
  · constructor
    · intro avoid y hy
      exact (area_trim d lev t ha).mpr ⟨tr.reaches hy,
        tr.outside d lev ha.1 (ha.before d lev) (fun hh => avoid _ hh rfl) hy⟩
    · intro sub y hy eq
      have he := Option.some.inj eq
      exact ((area_trim d lev t ha).mp (sub hy)).2 (.inl he.symm)

omit d lev in
theorem full_move (f : u.2 = false) (e : N.Edge u.1 x) {b : Bool} (k : N.Live (x,b)) :
    N.Move u (x,b) :=
  ⟨⟨none,.inl ⟨f,rfl⟩⟩,k,e,fun _ h => (area_full f).mpr ((Reaches.edge e).trans h.1)⟩

theorem pick_move (lf : N.Live u) (e : N.Edge u.1 x)
    (hx : x ∈ A) (sub : A ⊆ N.area u) (tr : N.Trace p x T A) :
    ∃ flag, N.Move u (x,flag) ∧ A ⊆ N.area (x,flag) := by
  rcases lf.cases with f|⟨h,f,t⟩
  · exact ⟨false,full_move f e Live.full,fun _ hy => (area_full rfl).mpr (tr.reaches hy)⟩
  have out := ((area_trim d lev f t).mp (sub hx)).2
  by_cases c : N.Below x h
  · have k := t.child d lev e c (fun i => out (.inl i.symm))
    refine ⟨true,⟨lf,.trim k,e,?_⟩,?_⟩
    · intro y hy
      have z := (area_trim d lev rfl k).mp hy
      exact (area_trim d lev f t).mpr ⟨(Reaches.edge e).trans z.1,z.2⟩
    · intro y hy
      exact (area_trim d lev rfl k).mpr ⟨tr.reaches hy,((area_trim d lev f t).mp (sub hy)).2⟩
  · refine ⟨false,⟨lf,.full,e,?_⟩,fun _ hy => (area_full rfl).mpr (tr.reaches hy)⟩
    intro y hy
    apply (area_trim d lev f t).mpr
    have k : N.Below x y := hy.1
    refine ⟨(Reaches.edge e).trans k,?_⟩
    have reach : N.Below h y → N.Below h x := by
      apply Reaches.induct k (P := fun i => ¬N.Below i h → N.Below h y → N.Below h i) _ _ c
      · exact fun _ e => e
      · intro i j e' ih m z
        have bad : ¬N.Below j h := fun r => m ((Reaches.edge e').trans r)
        exact bypass d lev t.1 e' (fun v => bad (.inl v)) (ih bad z)
    exact fun z => out (reach z)

omit d lev in
theorem choice_full (f : u.2 = false) (e : N.Edge u.1 x) :
    N.Move u (x,false) := full_move f e Live.full

theorem arm_pair (f : u.2 = false) (ea : N.Edge u.1 a) (eb : N.Edge u.1 b)
    (ne : a ≠ b) (gall : N.Gall u.1 h l m) (ta : N.Trace p a T A)
    (na : a ∈ A) (away : h ∉ A) :
    N.Pair u (a,true) (b,false) ∧ A ⊆ N.area (a,true) := by
  have ht := (gall.in_arm d lev ea).resolve_left (fun he => away (he ▸ na))
  refine ⟨⟨full_move f ea (.trim ht),choice_full f eb,ne,Set.disjoint_left.mpr ?_⟩,?_⟩
  · intro y hy hz
    have s := (area_trim d lev rfl ht).mp hy
    exact s.2 (gall.common d lev ea eb ne s.1 hz.1)
  · intro y hy
    exact (area_trim d lev rfl ht).mpr ⟨ta.reaches hy,
      ta.outside d lev ht.1 (ht.before d lev) away hy⟩

theorem pick_pair (lf : N.Live u) (ea : N.Selected p u.1 a) (eb : N.Selected p u.1 b)
    (ne : a ≠ b) (ta : N.Trace p a T A) (tb : N.Trace p b U B)
    (na : a ∈ A) (nb : b ∈ B) (sa : A ⊆ N.area u) (sb : B ⊆ N.area u) :
    ∃ i j, N.Pair u (a,i) (b,j) ∧ A ⊆ N.area (a,i) ∧ B ⊆ N.area (b,j) := by
  obtain ⟨i,ma,ia⟩ := pick_move d lev lf ea.1 na sa ta
  obtain ⟨j,mb,jb⟩ := pick_move d lev lf eb.1 nb sb tb
  by_cases dis : Disjoint (N.area (a,i)) (N.area (b,j))
  · exact ⟨i,j,⟨ma,mb,ne,dis⟩,ia,jb⟩
  obtain ⟨x,ax,bx⟩ := Set.not_disjoint_iff.mp dis
  obtain ⟨h,l,m,gall,z⟩ := gall_below d ea.1 eb.1 ne ax.1 bx.1
  have f : u.2 = false := by
    rcases lf.cases with f|⟨g,t,hg,s,r,q,p₁,p₂,p₃,p₄,p₅⟩
    · exact f
    have eq := gall.unique d lev (show N.Gall s g r q from ⟨p₁,p₂,p₃,p₄⟩)
      (x := u.1) (.inl rfl) (.inr p₅)
    exact ((ma.2.2.2 ax).2 t g ⟨hg,s,r,q,p₁,p₂,p₃,p₄,p₅⟩ (eq ▸ z)).elim
  by_cases ha : h ∈ A
  · have hb : h ∉ B := fun k => ne (seen_unique d ea eb (ta.sees ha) (tb.sees k))
    obtain ⟨w,w'⟩ := arm_pair d lev f eb.1 ea.1 (Ne.symm ne) gall tb nb hb
    exact ⟨false,true,w.swap,fun _ hy => (area_full rfl).mpr (ta.reaches hy),w'⟩
  · obtain ⟨w,w'⟩ := arm_pair d lev f ea.1 eb.1 ne gall ta na ha
    exact ⟨true,false,w,w',fun _ hy => (area_full rfl).mpr (tb.reaches hy)⟩

end Network

end SparseMasn
