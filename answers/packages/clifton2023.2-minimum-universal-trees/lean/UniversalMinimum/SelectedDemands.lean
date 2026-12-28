module

public import UniversalMinimum.Profiles

@[expose] public section

namespace UniversalMinimum

def demandClosure (D : Finset Tree) : Finset Tree := D.biUnion finiteTargets

theorem demandClosure_closed (D : Finset Tree) : Closed (demandClosure D) := by
  intro a b h
  obtain ⟨root,hm,m⟩ := Finset.mem_biUnion.mp h
  obtain ⟨ha,hb⟩ := daughters_mem m
  exact ⟨Finset.mem_biUnion.mpr ⟨root,hm,ha⟩,Finset.mem_biUnion.mpr ⟨root,hm,hb⟩⟩

theorem demands_le_closure (D : Finset Tree) : D ⊆ demandClosure D :=
  fun T h => Finset.mem_biUnion.mpr ⟨T,h,self_mem_targets T⟩

/-- A finite demand family independently of the sizes of its members. -/
def feasible (D : Finset Tree) (m : ℕ) : Bool :=
  (frontier (demandClosure D) m).any (fun h => decide (D ⊆ profile (demandClosure D) h))

/-- The exact frontier test applies to every finite trial demand set. -/
theorem feasible_iff (D : Finset Tree) (m : ℕ) :
    feasible D m=true ↔ ∃ H, leaves H=m ∧ ∀ t∈D, Emb t H := by
  constructor
  · intro yes
    obtain ⟨H,hm,hD⟩ := List.any_eq_true.mp yes
    exact ⟨H,frontier_size _ hm,fun t ht => (mem_profile.mp ((of_decide_eq_true hD :
      D ⊆ profile (demandClosure D) H) ht)).2⟩
  · rintro ⟨H,rfl,ok⟩
    obtain ⟨V,vm,sub⟩ := frontier_dominates _ (demandClosure_closed D) (H:=H)
    apply List.any_eq_true.mpr
    refine ⟨V,vm,decide_eq_true ?_⟩
    exact fun t ht => sub (mem_profile.mpr ⟨demands_le_closure _ ht,ok t ht⟩)

/-- A failed trial rules out every stronger demand set at the same budget. -/
theorem infeasible_superset {D E : Finset Tree} (extend : D ⊆ E) (m : ℕ)
    (fail : feasible D m = false) : feasible E m = false := by
  cases h : feasible E m with
  | false => rfl
  | true =>
    obtain ⟨H,hm,yes⟩ := (feasible_iff E m).mp h
    have success := (feasible_iff D m).mpr ⟨H,hm,fun t ht => yes t (extend ht)⟩
    simp [fail] at success

end UniversalMinimum
