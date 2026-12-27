module

public import ReflectiveLevel.Clades
public import ReflectiveLevel.Factor

set_option autoImplicit false

@[expose] public section

namespace ReflectiveLevel

open Finset Relation

variable {V X Y : Type} {E F R S : V → V → Prop} {a b c x y z u v w ρ : V}
    {L : X → V} {T : Profile X} {k r s : ℕ} {N : Network X s}
variable {i j l : X} {W : Type} {D : W → W → Prop} {σ : W} {M : X → W}

lemma no_omission [Fintype V] [Fintype W] [Fintype X] (g : Real E ρ L)
    (h : mass E ≤ 1) (d : Real D σ M) (tr : SNTrivial (Shown D M))
    (inc : Contains (Shown D M) (Shown E L))
    (q : Shown D M i j l) (p : Shown E L i l j) (no : ¬ Shown D M i l j) : False := by
  have dt := q.1
  have common : ∀ R, Sel D R → Close R (M i) (M j) (M l) := by
    intro R r
    rcases resolution d r dt with t|t|t
    · exact t
    · exact (no ⟨p.1,R,r,t⟩).elim
    exact (two_orientations g.toFrame h (inc _ _ _ q) p
      (inc j l i ⟨⟨dt.2.2,dt.1.symm,dt.2.1.symm⟩,R,r,t⟩)).elim
  obtain ⟨z,jz,fork⟩ := rank_fork g.toFrame h (inc _ _ _ q) p
  have stable {a b} (in_a : Path E z (L a)) (out_b : ¬ Path E z (L b)) :
      Stable D M a :=
    (rank_stable tr g inc h jz in_a out_b).transport d inc
  rcases fork with ⟨t,n,_⟩|⟨n,t,_⟩|⟨n,_,t⟩
  · exact no_arm tr ⟨dt.1.symm,dt.2.2,dt.2.1⟩ (stable t n) (fun _ r => (common _ r).swap)
  · exact no_arm tr dt (stable t n) common
  exact no_span tr dt (stable t n) common

lemma rank_reflects [Fintype V] [Fintype X] (g : Real E ρ L) (h : mass E ≤ 1)
    (reflective : Reflective T) (tr : SNTrivial T) (inc : Contains T (Shown E L)) :
    Shown E L = T := by
  obtain ⟨k,s,N,b,_,rfl⟩ := reflective
  rw [display_eq b] at tr inc ⊢
  funext i j l
  apply propext
  refine ⟨?_,inc _ _ _⟩
  intro p
  by_contra no
  rcases shown_dense (graph b) i j l p.1 with q|q|q
  · exact no q
  · exact no_omission g h (graph b) tr inc q p no
  exact no_omission g h (graph b) tr inc q ((shown_wf _ _).1 _ _ _ |>.mp p)
    (fun t => no (((shown_wf _ _).1 _ _ _).mpr t))

lemma trivial_agreement [Fintype X] (reflective : Reflective T) (tr : SNTrivial T)
    (bound : k ≤ 1) (h : ConsistentCap T k) : ReflectCap T k := by
  obtain ⟨s,N,b,c,p⟩ := h
  rw [display_eq b] at p
  have := b.nonempty
  obtain ⟨F,g,m,r⟩ := compress tr (graph b) ((cap_iff b).mpr c) p
  rw [← r] at p
  obtain ⟨t,M,bm,cm,_,d⟩ := realize g (cap_of_mass m)
  exact ⟨t,M,bm,cm,d.trans (rank_reflects g (m.trans bound) reflective tr p)⟩

lemma agreement [Fintype X] (reflective : Reflective T) (bound : k ≤ 1) :
    ConsistentCap T k ↔ ReflectCap T k := by
  obtain ⟨ne,w,d⟩ := reflective.data
  obtain ⟨H,v⟩ := hierarchy_exists T
  have u := uniform_reflection reflective v
  refine ⟨?_,ReflectCap.contains⟩
  intro h
  have lower := ((factor_with_nonempty T w d H v u k).mp h).2
  refine (factor_reflection T w d H v u k).mpr ⟨ne,?_⟩
  intro A sn big
  have n : Node T H A := ⟨w,d,v,sn,big⟩
  exact trivial_agreement (n.inherited u reflective) n.trivial bound (lower A sn big)

end ReflectiveLevel
