module

public import ReflectiveLevel.Masks
public import ReflectiveLevel.FixJoin
public import ReflectiveLevel.Uniform

set_option autoImplicit false

@[expose] public section

namespace ReflectiveLevel

open Finset Relation

variable {V X Y : Type} {E F R S : V → V → Prop} {a b c x y z u v w ρ : V}
    {L : X → V} {T : Profile X} {k r s : ℕ} {N : Network X s}

namespace Gap

lemma isolate {a b c d : Prop} (x : ExactlyOne b a c)
    (y : ExactlyOne a c d) (z : ExactlyOne b c d) : ¬ a ∧ ¬ b ∧ c ∧ ¬ d := by
  rcases x with ⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩ <;>
    rcases y with ⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩ <;>
    rcases z with ⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩ <;>
    first | contradiction | exact ⟨by assumption,by assumption,by assumption,by assumption⟩

lemma quad_impossible {a b c d : Prop} (x : ExactlyOne a b c) (y : ExactlyOne d a b)
    (z : ExactlyOne a c d) (w : ExactlyOne d b c) : False := by
  rcases x with ⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩ <;>
    rcases y with ⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩ <;>
    rcases z with ⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩ <;>
    rcases w with ⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩ <;> contradiction

instance distinct_decidable (a b c : Taxon) : Decidable (DistinctTriple a b c) := by
  unfold DistinctTriple
  infer_instance

variable [Fintype V] {M : Taxon → V}

lemma four_ambiguous (g : Real E ρ M) (h : mass E ≤ 1)
    {a m : Taxon} (am : a ≠ m) (bm : 2 ≠ m) (cm : 3 ≠ m) (dm : 4 ≠ m)
    (rows : Gap a 2 3 ∧ Gap a 3 2 ∧ Gap 4 a 2 ∧ Gap 4 2 a ∧ Gap a 3 4 ∧ Gap a 4 3)
    (keep : ∀ i j l, i ≠ m → j ≠ m → l ≠ m → Gap i j l → Shown E M i j l) : False := by
  obtain ⟨p,q,t,r,u,v⟩ := rows
  obtain ⟨z,j,f⟩ := rank_fork g.toFrame h (keep _ _ _ am bm cm p) (keep _ _ _ am cm bm q)
  exact quad_impossible f
    (rank_control g.toFrame h j (keep _ _ _ dm am bm t) (keep _ _ _ dm bm am r))
    (rank_control g.toFrame h j (keep _ _ _ am cm dm u) (keep _ _ _ am dm cm v))
    (rank_control g.toFrame h j (keep _ _ _ dm bm cm (by decide +kernel))
      (keep _ _ _ dm cm bm (by decide +kernel)))

lemma surviving (g : Real E ρ M) (h : mass E ≤ 1)
    (sub : Contains (Shown E M) Gap) (special : Shown E M 0 4 1)
    (keep : ∀ i j l : Taxon, i ≠ 4 → j ≠ 4 → l ≠ 4 → Gap i j l → Shown E M i j l) :
    False := by
  have a : Shown E M 1 0 2 := keep _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  have b : Shown E M 1 2 0 := keep _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  have c : Shown E M 0 2 3 := keep _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  have d : Shown E M 0 3 2 := keep _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  have e : Shown E M 1 2 3 := keep _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  have f : Shown E M 1 3 2 := keep _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  obtain ⟨z,j,t⟩ := rank_fork g.toFrame h a b
  obtain ⟨p0,p1,p2,_⟩ := isolate t (rank_control g.toFrame h j c d) (rank_control g.toFrame h j e f)
  obtain ⟨_,S,s,x⟩ := special
  have p4 : ¬ Path E z (M 4) := by
    intro p
    have r := (rank_closed h j).close g.toFrame s p p2 p0
    have bad := sub 2 0 1 ⟨by decide +kernel,S,s,x.swap.replace_first s r⟩
    exact (by decide +kernel : ¬ Gap 2 0 1) bad
  obtain ⟨_,R,r,y⟩ := b
  have fixed := rank_away h j s r p0 p4 p1 x
  have bad := sub 1 2 4 ⟨by decide +kernel,R,r,y.replace_out r fixed⟩
  exact (by decide +kernel : ¬ Gap 1 2 4) bad

lemma rank_two (g : Real E ρ M) (h : mass E ≤ 2) (eq : Shown E M = Gap) : False := by
  have tr : SNTrivial (Shown E M) := eq.symm ▸ trivial
  have a : Shown E M 0 1 4 := eq.symm ▸ full.1
  have b : Shown E M 0 4 1 := eq.symm ▸ full.2.1
  obtain ⟨F,d,t,sub,special,m,keep⟩ := low_choice g tr h a b
  rw [eq] at sub keep
  by_cases m0 : 0 = m
  · subst m
    exact four_ambiguous (a:=1) d t (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) keep
  by_cases m1 : 1 = m
  · subst m
    exact four_ambiguous (a:=0) d t (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) keep
  by_cases m4 : 4 = m
  · subst m
    exact surviving d t sub special keep
  exact two_orientations d.toFrame t (keep _ _ _ m0 m1 m4 full.1) special
    (keep _ _ _ m1 m4 m0 full.2.2)

lemma no_containment : ¬ ConsistentCap Gap 1 := by
  rintro ⟨n,N,b,c,h⟩
  rw [display_eq b] at h
  obtain ⟨F,g,m,r⟩ := compress trivial (graph b) ((cap_iff b).mpr c) h
  rw [← r] at h
  exact two_orientations g.toFrame m (h _ _ _ full.1) (h _ _ _ full.2.1) (h _ _ _ full.2.2)

lemma no_reflection : ¬ ReflectCap Gap 2 := by
  rintro ⟨n,N,b,c,h⟩
  rw [display_eq b] at h
  obtain ⟨F,g,m,r⟩ := compress trivial (graph b) ((cap_iff b).mpr c)
    (show Contains Gap (Shown _ _) from h.symm ▸ (show Contains Gap Gap from fun _ _ _ t => t))
  exact rank_two g m (r.trans h)

end Gap

end ReflectiveLevel
