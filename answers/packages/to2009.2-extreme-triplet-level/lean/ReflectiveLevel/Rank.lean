module

public import ReflectiveLevel.Cost

set_option autoImplicit false

@[expose] public section

namespace ReflectiveLevel

open Finset Relation

variable {V X Y : Type} {E F R S : V → V → Prop} {a b c x y z u v w ρ : V}
    {L : X → V} {T : Profile X} {k r s : ℕ} {N : Network X s}
variable {i j l : X}

lemma closed_last (last : ∀ v, Interior E z v → ¬ Join E v) : Closed E z := by
  intro u v e h ne
  have one : One (Inp E v) := not_not.mp (last v ⟨h,ne⟩)
  rcases h.cases_tail with eq|⟨a,p,q⟩
  · exact (ne eq).elim
  exact one q e ▸ p

lemma rank_one [Fintype V] (h : mass E ≤ 1) : One (Join E) := one_iff.mpr h

lemma rank_closed [Fintype V] (h : mass E ≤ 1) (j : Join E z) : Closed E z :=
  closed_last fun _ e t => e.2 (rank_one h t j)

lemma path_away (sub : Part S E) (agree : ∀ ⦃u v⦄, v ≠ z → (S u v ↔ R u v))
    (out : ¬ Path E z v) (p : Path S u v) : Path R u v := by
  induction p with
  | refl => exact .refl
  | @tail x y q e ih =>
    exact .tail (ih (fun t => out (t.tail (sub e))))
      ((agree (fun t => out (by rw [t]))).mp e)

lemma close_away (s : Sel E S) (r : Sel E R)
    (agree : ∀ ⦃u v⦄, v ≠ z → (S u v ↔ R u v))
    (na : ¬ Path E z a) (nb : ¬ Path E z b) (nc : ¬ Path E z c)
    (p : Close S a b c) : Close R a b c := by
  obtain ⟨u,i,j,k⟩ := p
  exact ⟨u,path_away s.sub agree na i,path_away s.sub agree nb j,
    fun q => k (path_away r.sub (fun _ _ n => (agree n).symm) nc q)⟩

lemma rank_agree [Fintype V] (h : mass E ≤ 1) (j : Join E z) (s : Sel E S) (r : Sel E R)
    (ne : v ≠ z) : S u v ↔ R u v :=
  sel_agree s r fun t => ne (rank_one h t j)

lemma rank_away [Fintype V] (h : mass E ≤ 1) (j : Join E z) (s : Sel E S) (r : Sel E R)
    (na : ¬ Path E z a) (nb : ¬ Path E z b) (nc : ¬ Path E z c)
    (p : Close S a b c) : Close R a b c :=
  close_away s r (fun _ _ t => rank_agree h j s r t) na nb nc p

lemma different_join (s : Sel E S) (r : Sel E R) (ne : S ≠ R) :
    ∃ z, Join E z := by
  by_contra! none
  exact ne (s.eq r (fun _ _ t => (sel_agree s r (none _)).mp t))

lemma parent_identifies [Fintype V] (h : mass E ≤ 1) (j : Join E z)
    (s : Sel E S) (r : Sel E R) (a : S u z) (b : R u z) : S = R := by
  apply s.eq r
  intro x y t
  by_cases eq : y = z
  · subst y
    exact (s.one a t) ▸ b
  exact (rank_agree h j s r eq).mp t

lemma two_switches [Fintype V] (g : Frame E ρ) (h : mass E ≤ 1) (s : Sel E S) (r : Sel E R)
    (ne : S ≠ R) (t : Sel E F) : F = S ∨ F = R := by
  obtain ⟨z,j⟩ := different_join s r ne
  obtain ⟨_,_,e,_⟩ := fail_one j
  obtain ⟨a,p⟩ := s.enter e
  obtain ⟨b,q⟩ := r.enter e
  obtain ⟨c,u⟩ := t.enter e
  have ab : a ≠ b := fun d => ne (parent_identifies h j s r p (d.symm ▸ q))
  rcases g.pin z (s.sub p) (r.sub q) (t.sub u) ab with eq|eq
  · subst c
    exact .inl (parent_identifies h j t s u p)
  subst c
  exact .inr (parent_identifies h j t r u q)

lemma two_orientations [Fintype V] (g : Frame E ρ) (h : mass E ≤ 1)
    (p : Shown E L i j l) (q : Shown E L i l j) (t : Shown E L j l i) : False := by
  obtain ⟨_,S,s,a⟩ := p
  obtain ⟨_,R,r,b⟩ := q
  obtain ⟨_,F,f,c⟩ := t
  rcases two_switches g h s r (fun e => conflict r (e ▸ a) b) f with e|e
  · exact conflict s a.swap (e ▸ c)
  exact conflict r b.swap (e ▸ c.swap)

def ExactlyOne (a b c : Prop) :=
  (a ∧ ¬ b ∧ ¬ c) ∨ (¬ a ∧ b ∧ ¬ c) ∨ (¬ a ∧ ¬ b ∧ c)

lemma rank_fork [Fintype V] (g : Frame E ρ) (h : mass E ≤ 1)
    (p : Shown E L i j l) (q : Shown E L i l j) :
    ∃ z, Join E z ∧ ExactlyOne (Path E z (L i)) (Path E z (L j)) (Path E z (L l)) := by
  obtain ⟨_,S,s,a⟩ := p
  obtain ⟨_,R,r,b⟩ := q
  obtain ⟨z,t⟩ := different_join s r (fun e => conflict r (e ▸ a) b)
  have cl := rank_closed h t
  refine ⟨z,t,?_⟩
  by_cases zi : Path E z (L i)
  · have nl : ¬ Path E z (L l) :=
      fun zl => conflict r (cl.transfer_inside g s r zi zl
        (fun _ _ u => rank_agree h t s r u.2) a) b
    exact .inl ⟨zi,fun zj => conflict r (cl.close g r zi zj nl) b,nl⟩
  by_cases zj : Path E z (L j)
  · exact .inr (.inl ⟨zi,zj,fun zl => conflict s a.swap (cl.close g s zj zl zi)⟩)
  refine .inr (.inr ⟨zi,zj,?_⟩)
  by_contra zl
  exact conflict r (rank_away h t s r zi zj zl a) b

lemma rank_control [Fintype V] (g : Frame E ρ) (h : mass E ≤ 1) (t : Join E z)
    (p : Shown E L i j l) (q : Shown E L i l j) :
    ExactlyOne (Path E z (L i)) (Path E z (L j)) (Path E z (L l)) := by
  obtain ⟨y,j,r⟩ := rank_fork g h p q
  exact rank_one h j t ▸ r

end ReflectiveLevel
