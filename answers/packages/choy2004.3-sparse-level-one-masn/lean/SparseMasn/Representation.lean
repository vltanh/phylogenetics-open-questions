module

public import SparseMasn.Regions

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


def Fits (N : Network n v) (u : State v) (T : Tree n) : Prop :=
  ∃ p, N.Choice p ∧ ∃ A, N.Trace p u.1 T A ∧ A ⊆ N.area u

variable (d : N.Valid) (lev : N.BlockLevelOne)

include d
theorem Fits.empty (s : State v) : N.Fits s .empty := by
  obtain ⟨p,k⟩ := choice_exists d
  exact ⟨p,k,∅,.empty _,Set.empty_subset _⟩

include lev

theorem Fits.leaf (e : N.label u.1 = some i) : N.Fits u (.leaf i) := by
  obtain ⟨p,k⟩ := choice_exists d
  exact ⟨p,k,_,.leaf e,Set.singleton_subset_iff.mpr (area_self d lev _)⟩

theorem Fits.descend (m : N.Move u i₁) (t : N.Fits i₁ T) : N.Fits u T := by
  by_cases nt : T = .empty
  · exact nt.symm ▸ Fits.empty d u
  obtain ⟨p,ch,A,tr,sub⟩ := t
  let q := fun v => if v = i₁.1 then u.1 else p v
  have ok : N.Choice q := by
    intro a h
    unfold q
    split
    · subst a; exact m.2.2.1
    · exact ch _ h
  have same := tr.rename (p' := q) (fun y _ ne => by simp [q,ne]) d
  exact ⟨q,ok,_,.step ⟨m.2.2.1,by simp [q]⟩ nt same,
    Set.insert_subset (area_self d lev _) (sub.trans m.2.2.2)⟩

theorem Fits.join (m : N.Pair u i₁ i₂) (t : N.Fits i₁ T) (r : N.Fits i₂ U)
    (nt : T ≠ .empty) (nu : U ≠ .empty) : N.Fits u (.join T U) := by
  obtain ⟨p,ch,A,ta,sa⟩ := t
  obtain ⟨q,co,B,tb,sb⟩ := r
  have dis : ∀ ⦃x⦄, x ∈ A → x ∉ B :=
    fun _ h k => Set.disjoint_left.mp m.2.2.2 (sa h) (sb k)
  let f := fun v => if v = i₁.1 ∨ v = i₂.1 then u.1 else if v ∈ A then p v else q v
  have ok : N.Choice f := by
    intro a h
    unfold f
    split
    · rename_i w
      rcases w with rfl|rfl
      · exact m.1.2.2.1
      · exact m.2.1.2.2.1
    · split
      · exact ch _ h
      · exact co _ h
  have left : N.Trace f i₁.1 T A := by
    apply ta.rename _ d
    intro y hy ne
    have nb : y ≠ i₂.1 := fun e => dis hy (e.symm ▸ tb.contains nu)
    simp [f,hy,ne,nb]
  have right : N.Trace f i₂.1 U B := by
    apply tb.rename _ d
    intro y hy ne
    have nb : y ≠ i₁.1 := fun e => dis (e.symm ▸ ta.contains nt) hy
    have nh : y ∉ A := fun h => dis h hy
    simp [f,nh,ne,nb]
  exact ⟨f,ok,_,.fork ⟨m.1.2.2.1,by simp [f]⟩ ⟨m.2.1.2.2.1,by simp [f]⟩
    m.2.2.1 nt nu left right,Set.insert_subset (area_self d lev _)
    (Set.union_subset (sa.trans m.1.2.2.2) (sb.trans m.2.1.2.2.2))⟩

theorem accepts_sound (t : Accepts N.states u T) : N.Fits u T := by
  induction t with
  | empty => exact Fits.empty d _
  | literal e => exact Fits.leaf d lev (literal_iff.mp e).2
  | descend e _ ih => exact Fits.descend d lev (move_iff.mp e) ih
  | join m nt nu _ _ ih jh => exact Fits.join d lev (pair_iff.mp m) ih jh nt nu
  | swapped m nt nu _ _ ih jh => exact Fits.join d lev (pair_iff.mp m).swap ih jh nt nu

theorem accepts_complete (tr : N.Trace p x T A) (flag : Bool) (lf : N.Live (x,flag))
    (sub : A ⊆ N.area (x,flag)) : Accepts N.states (x,flag) T := by
  induction tr generalizing flag with
  | empty => exact .empty _
  | leaf e => exact .literal (literal_iff.mpr ⟨lf,e⟩)
  | step e ne ta ih =>
    obtain ⟨i,m,s⟩ := pick_move d lev lf e.1 (ta.contains ne) (Set.insert_subset_iff.mp sub).2 ta
    exact .descend (move_iff.mpr m) (ih i m.2.1 s)
  | fork e f ne nt nu ta tb ih jh =>
    obtain ⟨sa,sb⟩ := Set.union_subset_iff.mp (Set.insert_subset_iff.mp sub).2
    obtain ⟨i,j,m,a,b⟩ := pick_pair d lev lf e f ne ta tb (ta.contains nt) (tb.contains nu) sa sb
    exact .join (pair_iff.mpr m) nt nu (ih i m.1.2.1 a) (jh j m.2.1.2.1 b)

theorem accepts_legal (k : N.Legal u τ) :
    Accepts N.states u T ↔ N.Displays u.1 τ T := by
  rw [display_trace d]
  constructor
  · intro t
    obtain ⟨p,c,A,tr,s⟩ := accepts_sound d lev t
    exact ⟨p,c,A,tr,(legal_trace d lev k tr).mpr s⟩
  · rintro ⟨p,_,A,tr,s⟩
    exact accepts_complete d lev tr u.2 ⟨_,k⟩ ((legal_trace d lev k tr).mp s)

omit d lev in
theorem dead (bad : ¬N.Live u) (t : Accepts N.states u T) : T = .empty := by
  cases t with
  | empty => rfl
  | literal e => exact (bad (literal_iff.mp e).1).elim
  | descend e _ => exact (bad (move_iff.mp e).1).elim
  | join m _ _ _ _ => exact (bad (pair_iff.mp m).1.1).elim
  | swapped m _ _ _ _ => exact (bad (pair_iff.mp m).1.1).elim

theorem represents : N.states.Represents N := by
  refine ⟨fun _ _ => accepts_legal d lev (.inl ⟨rfl,rfl⟩),
    fun _ _ h _ => accepts_legal d lev (.inr ⟨_,rfl,h,rfl⟩),?_,
    fun _ _ e => (move_iff.mp e).2.2.1,fun _ _ _ e =>
      ⟨move_iff.mpr (pair_iff.mp e).1,move_iff.mpr (pair_iff.mp e).2.1⟩⟩
  intro x k T
  refine ⟨dead ?_,by rintro rfl; exact .empty _⟩
  intro lf
  rcases lf.cases with e|⟨h,_,p⟩
  · contradiction
  · exact k ⟨h,p⟩

end Network

end SparseMasn
