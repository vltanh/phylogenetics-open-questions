module

public import ReflectiveLevel.Export
public import ReflectiveLevel.Transfer

set_option autoImplicit false

@[expose] public section

namespace ReflectiveLevel

open Finset Relation

variable {V X Y : Type} {E F R S : V → V → Prop} {a b c x y z u v w ρ : V}
    {L : X → V} {T : Profile X} {k r s : ℕ} {N : Network X s}

lemma Sel.unfix (r : Sel E R) {P : V → Prop} (s : Sel (Fixed E R P) S) : Sel E S := by
  refine ⟨fun _ _ e => (s.sub e).1,?_,s.one⟩
  intro u v e
  obtain ⟨x,h⟩ := r.enter e
  exact s.enter (retains r P h)

lemma fixed_eq (r : Sel E R) {P : V → Prop}
    (h : Contains (Shown E L) (Shown (Fixed E R P) L)) :
    Shown (Fixed E R P) L = Shown E L := by
  funext i j l
  apply propext
  refine ⟨?_,h _ _ _⟩
  rintro ⟨dt,S,s,c⟩
  exact ⟨dt,S,r.unfix s,c⟩

lemma Closed.sn [Fintype V] [Fintype X] (h : Closed E z) (g : Frame E ρ)
    (p : Contains T (Shown E L)) : SNSet T (region fun i => Path E z (L i)) := by
  intro i j l
  simp only [mem_region]
  intro a b c
  constructor
  · intro t
    obtain ⟨_,S,s,q⟩ := p _ _ _ t
    exact conflict s q (h.close g s a b c)
  intro t
  obtain ⟨_,S,s,q⟩ := p _ _ _ t
  exact conflict s q (h.close g s b a c)

lemma SNTrivial.cluster [Fintype V] [Fintype X] (tr : SNTrivial T) (h : Closed E z)
    (g : Frame E ρ) (p : Contains T (Shown E L)) :
    One (fun i => Path E z (L i)) ∨ ∀ i, Path E z (L i) := by
  rcases tr _ (h.sn g p) with one|all
  · exact .inl (one_iff.mpr one)
  exact .inr (fun i => (mem_region (v:=i) (P:=fun j => Path E z (L j))).mp
    (by rw [eq_univ_of_card _ all];exact mem_univ _))

lemma Closed.inside [Fintype V] (h : Closed E z) (g : Frame E ρ)
    (r : Sel E R) (all : ∀ i, Path E z (L i)) :
    Shown (Fixed E R (Interior E z)) L = Shown E L := by
  apply fixed_eq r
  rintro i j l ⟨dt,S,s,q⟩
  exact ⟨dt,_,r.fixed s _,h.transfer_inside g s (r.compose s _) (all i) (all l)
    (fun _ _ i => (mixed_in i).symm) q⟩

lemma Closed.outside [Fintype V] (h : Closed E z) (g : Frame E ρ)
    (r : Sel E R) (one : One (fun i => Path E z (L i))) :
    Shown (Fixed E R (fun w => ¬ Interior E z w)) L = Shown E L := by
  apply fixed_eq r
  rintro i j l ⟨dt,S,s,q⟩
  exact ⟨dt,_,r.fixed s _,h.transfer_outside g s (r.compose s _)
    (fun _ _ i => (mixed_in (P:=fun v => ¬ Interior E z v) i).symm)
    (fun p => dt.1 (one p.1 p.2)) q (.inl rfl) (.inl rfl) (.inl rfl)⟩

lemma compress [Fintype V] [Fintype X] (tr : SNTrivial T)
    (g : Real E ρ L) (c : Cap E k) (p : Contains T (Shown E L)) :
    ∃ F, Real F ρ L ∧ mass F ≤ k ∧ Shown F L = Shown E L := by
  induction eq : mass E using Nat.strong_induction_on generalizing E with
  | ind n ih =>
    by_cases high : k < mass E
    · obtain ⟨z,d,⟨a,ja,ia⟩,b,jb,ib⟩ := separating_cut g.toFrame c high
      obtain ⟨R,r⟩ := exists_sel E
      have reduce (P : V → Prop) (lt : mass (Fixed E R P) < mass E)
          (same : Shown (Fixed E R P) L = Shown E L) :
          ∃ F, Real F ρ L ∧ mass F ≤ k ∧ Shown F L = Shown E L := by
        obtain ⟨F,f,m,t⟩ := ih _ (lt.trans_eq eq) (g.fixed r P)
          (c.sub (fixed_sub R P)) (by rw [same];exact p) rfl
        exact ⟨F,f,m,t.trans same⟩
      rcases tr.cluster d.1 g.toFrame p with one|all
      · exact reduce _ (smaller r _ ja (not_not.mpr ia)) (d.1.outside g.toFrame r one)
      exact reduce _ (smaller r _ jb ib) (d.1.inside g.toFrame r all)
    exact ⟨E,g,le_of_not_gt high,rfl⟩

lemma exact_budget [Fintype X] (tr : SNTrivial T) (b : Binary N)
    (c : LevelAtMost N k) (h : Contains T (Displays N)) :
    ∃ t, ∃ M : Network X t, Binary M ∧ LevelAtMost M k ∧ ReticulationCount M ≤ k ∧
      Displays M = Displays N := by
  have : Nonempty X := b.nonempty
  rw [display_eq b] at h ⊢
  obtain ⟨F,g,m,p⟩ := compress tr (graph b) ((cap_iff b).mpr c) h
  obtain ⟨t,M,b',c',r,q⟩ := realize g (cap_of_mass m)
  exact ⟨t,M,b',c',r.trans m,q.trans p⟩

lemma budget_iff [Fintype X] (tr : SNTrivial T) :
    ConsistentCap T k ↔ ∃ t, ∃ M : Network X t, Binary M ∧ ReticulationCount M ≤ k ∧
      Contains T (Displays M) := by
  constructor
  · rintro ⟨s,N,b,c,h⟩
    obtain ⟨t,M,b',_,r,p⟩ := exact_budget tr b c h
    exact ⟨t,M,b',r,by rw [p];exact h⟩
  rintro ⟨t,M,b,r,h⟩
  exact ⟨t,M,b,(cap_iff b).mp (cap_of_mass (by rw [mass_eq b];exact r)),h⟩

end ReflectiveLevel
