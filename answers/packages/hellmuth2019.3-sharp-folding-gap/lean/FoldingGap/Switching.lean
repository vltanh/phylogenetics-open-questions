module

public import FoldingGap.Side

@[expose] public section

noncomputable section
namespace FoldingGap
open Finset
open scoped Classical BigOperators

variable {V S : Type} {N : Graph V S} {z x y : V} {F : V → Prop}

theorem side_iff_switching (ok : Multi N) :
    Side N z F ↔ z ≠ N.root ∧ ∃ A, Switching N A ∧
      ∀ v, F v ↔ Relation.ReflTransGen A z v := by
  constructor
  · intro s
    have chooseParent (v : V) : ∃ p, v ≠ N.root → Arc N p v ∧ (v ≠ z → (F p ↔ F v)) := by
      by_cases h : v = N.root
      · exact ⟨N.root,fun e => (e h).elim⟩
      by_cases eq : v = z
      · obtain ⟨p,e⟩ := ok.has_parent h
        exact ⟨p,fun _ => ⟨e,fun d => (d eq).elim⟩⟩
      obtain ⟨p,e,g⟩ := s.select v h eq
      exact ⟨p,fun _ => ⟨e,fun _ => g⟩⟩
    choose p hp using chooseParent
    let A (u v : V) := v ≠ N.root ∧ u = p v
    have sw : Switching N A :=
      ⟨fun u v h => h.2.symm ▸ (hp v h.1).1,
        fun v ne => ⟨p v,⟨ne,rfl⟩,fun _ h => h.2⟩⟩
    have root (u : V) (h : F u) : Relation.ReflTransGen A z u := by
      induction u using WellFounded.induction (measure N.rank).wf with
      | h v ih =>
        by_cases eq : v = z
        · rw [eq]
        have n : v ≠ N.root := fun e => s.stem (e ▸ h)
        have r := ih (p v) (ok.increases _ _ (hp v n).1) (((hp v n).2 eq).mpr h)
        exact r.tail ⟨n,rfl⟩
    refine ⟨fun eq => s.stem (eq ▸ s.start),A,sw,fun v => ⟨root v,?_⟩⟩
    intro q
    induction q with
    | refl => exact s.start
    | @tail x y _ e ih =>
      by_cases ne : y = z
      · exact ne.symm ▸ s.start
      · exact ((hp y e.1).2 ne).mp (e.2 ▸ ih)
  · rintro ⟨ne,A,sw,h⟩
    refine ⟨?_,(h z).mpr .refl,?_⟩
    · intro r
      rcases ((h _).mp r).cases_tail with eq | ⟨u,_,a⟩
      · exact ne eq.symm
      · exact ok.no_parent _ (sw.use _ _ a)
    · intro v nv x
      obtain ⟨p,e,u⟩ := sw.parent v nv
      refine ⟨p,sw.use _ _ e,?_⟩
      rw [h,h]
      refine ⟨fun r => r.tail e,?_⟩
      intro g
      rcases g.cases_tail with eq|⟨q,r,a⟩
      · exact (x eq).elim
      · exact u q a ▸ r

end FoldingGap
