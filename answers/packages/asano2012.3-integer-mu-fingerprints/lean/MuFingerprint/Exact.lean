module

public import MuFingerprint.Moment
public import MuFingerprint.Main

@[expose] public section

namespace MuFingerprint

theorem sweep_moment {X G : Type*} [Fintype X] [DecidableEq X] [DecidableEq G]
    (L : Layout X G) {n : ℕ} (N : Network X n) (i : Fin n) :
    sweep L N i = moment L (pathCount N i) := by
  funext g k
  rw [sweep,eval_eq_linearHash,linearHash,moment,Finset.sum_filter]
  exact Finset.sum_congr rfl fun x _ => by split <;> simp_all

theorem exact_distance {X G H : Type*} [Fintype X] [DecidableEq X] [Fintype G]
    [DecidableEq G] [Fintype H] [DecidableEq H] (L : Layout X G) (R : Layout X H)
    {m n : ℕ} (N : Network X m) (N' : Network X n)
    (left : ∀ i, Profiled L (pathCount N i)) (right : ∀ j, Profiled R (pathCount N' j)) :
    distance (signatures L R N) (signatures L R N') = muDistance N N' := by
  let f (v : Vector X) := (moment L v,moment R v)
  have suff (v : Vector X) (e : v ∈ vectors N ∨ v ∈ vectors N') :
      Profiled L v ∨ Profiled R v := by
    rcases e with a | a
    · obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp a
      exact .inl (left i)
    · obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp a
      exact .inr (right i)
  have key {q} (K : Network X q) : signatures L R K = (vectors K).map f := by
    simp only [signatures,vectors,Multiset.map_map]
    apply Multiset.map_congr rfl
    intro i _
    simp only [f,Function.comp_apply,sweep_moment]
  rw [key,key,muDistance]
  exact distance_map_eq_of_injOn _ _ f fun v e w h => pair_of_layouts L R v w (suff v e) (suff w h)

end MuFingerprint
