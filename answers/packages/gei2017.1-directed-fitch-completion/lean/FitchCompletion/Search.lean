module

public import FitchCompletion.Forest
public import FitchCompletion.SearchDefs
public import FitchCompletion.OrderedDeletion

@[expose] public section

namespace FitchCompletion

open Finset
open scoped Classical
variable {V : Type} [Fintype V] {G H R : Digraph V} {k : ℕ} {a b c : V}

theorem accepts_iff (G : Digraph V) (k : ℕ) :
    accepts G (nonarcPath G) k ↔ Deletion G k := by
  constructor
  · rintro ⟨F,ok,sub,_,cost⟩
    exact ⟨F,ok,sub,cost⟩
  · rintro ⟨F,ok,sub,cost⟩
    exact ⟨F,ok,sub,fun _ _ p f => largest_sub ok sub _ _ f p,cost⟩

omit [Fintype V] in
theorem extends_closure (ok : Fitch H) (pres : Included R (nonarcs H)) (miss : ¬ H b c) :
    Included (coarsen R b c) (nonarcs H) := by
  intro x y path
  induction path with
  | refl => exact (forest_necessary ok).1 _
  | tail _ e ih =>
    exact missing_trans ok ih (by
      rcases e with h|⟨rfl,rfl⟩
      · exact pres _ _ h
      · exact miss)

/-- `lem:branch` An incomparable successor pair permits either missing direction. -/
theorem branch_rule (G : Digraph V) (k : ℕ) (p : R a b) (q : R a c) :
    accepts G R k ↔ accepts G (coarsen R b c) k ∨ accepts G (coarsen R c b) k := by
  constructor
  · rintro ⟨F,ok,sub,pres,cost⟩
    rcases ((forest_iff _).mp ok).2.2 a b c (pres _ _ p) (pres _ _ q) with e|e
    · exact .inl ⟨F,ok,sub,extends_closure ok pres e,cost⟩
    · exact .inr ⟨F,ok,sub,extends_closure ok pres e,cost⟩
  · rintro (⟨F,ok,sub,pres,cost⟩|⟨F,ok,sub,pres,cost⟩) <;>
      exact ⟨F,ok,sub,fun _ _ h => pres _ _ (.single (.inl h)),cost⟩

theorem lower_cost (h : accepts G R k) : deletions G (nonarcs R) ≤ k := by
  obtain ⟨F,_,_,pres,cost⟩ := h
  exact (deletion_monotone G (H := F) (fun _ _ e h => pres _ _ h e)).trans cost

/-- `lem:branch` A forest preorder gives the exact terminal cost. -/
theorem terminal_rule (h : ForestRelation R) (base : Included (nonarcs G) R) :
    accepts G R k ↔ deletions G (nonarcs R) ≤ k := by
  refine ⟨lower_cost,fun cost => ⟨nonarcs R,(forest_iff _).mpr ?_,?_,?_,cost⟩⟩
  · have eq : nonarcs (nonarcs R) = R := by funext x y; simp [nonarcs]
    rw [eq]
    exact h
  · intro x y hx
    by_contra no
    exact hx (base _ _ no)
  · exact fun _ _ a h => h a

/-- `lem:branch` Forcing a fresh nonarc increases the deletion lower bound. -/
theorem search_progress (base : Included (nonarcs G) R) (h : ¬ R b c) :
    deletions G (nonarcs R) < deletions G (nonarcs (coarsen R b c)) := by
  have mono (x y : V) : lost G (nonarcs R) x y ≤ lost G (nonarcs (coarsen R b c)) x y := by
    have incl : R x y → coarsen R b c x y := fun p => .single (.inl p)
    simp only [lost,nonarcs,not_not]
    split_ifs <;> grind
  apply sum_lt_sum (fun x _ => sum_le_sum (fun y _ => mono x y))
  refine ⟨b,mem_univ _,sum_lt_sum (fun y _ => mono _ _) ⟨c,mem_univ _,?_⟩⟩
  have arc : G b c := by
    by_contra bad
    exact h (base _ _ bad)
  have e : coarsen R b c b c := .single (.inr ⟨rfl,rfl⟩)
  simp [lost,nonarcs,h,e,arc]

omit [Fintype V] in
theorem closure_closed (R : Digraph V) : Closed (Relation.ReflTransGen R) :=
  ⟨fun _ => .refl,fun _ _ _ p q => p.trans q⟩

omit [Fintype V] in
theorem no_conflict (h : Closed R) (none : ¬ ∃ p, conflict R p) : ForestRelation R := by
  refine ⟨h.1,h.2,?_⟩
  intro x y z a b
  by_cases u : R y z
  · exact .inl u
  · exact .inr (by
      by_contra v
      exact none ⟨(y,z),u,v,x,a,b⟩)

theorem search_exact (G : Digraph V) (k t : ℕ) (cl : Closed R) (base : Included (nonarcs G) R)
    (room : k < t + deletions G (nonarcs R)) :
    search G k t R ↔ accepts G R k := by
  induction t generalizing R with
  | zero =>
    exact ⟨fun h => False.elim h,fun h => False.elim (by have := lower_cost h;omega)⟩
  | succ t ih =>
    rw [search]
    by_cases cap : deletions G (nonarcs R) ≤ k
    · rw [and_iff_right cap]
      split
      · rename_i nonempty
        have d := Classical.choose_spec nonempty
        obtain ⟨uv,vu,a,u,v⟩ := d
        have next (b c : V) (h : ¬R b c) :
            search G k t (coarsen R b c) ↔ accepts G (coarsen R b c) k := by
          have cost := search_progress base h
          exact ih (closure_closed _) (fun _ _ z => .single (.inl (base _ _ z))) (by omega)
        dsimp only
        rw [next _ _ uv,next _ _ vu,← branch_rule G k u v]
      · rename_i none
        rw [terminal_rule (no_conflict cl none) base]
        exact iff_of_true trivial cap
    · exact ⟨fun h => False.elim (cap h.1),fun h => False.elim (cap (lower_cost h))⟩

/-- `thm:search` Closure and binary branching decide the deletion budget. -/
theorem deletion_search (G : Digraph V) (k : ℕ) :
    search G k (k+1) (nonarcPath G) ↔ Deletion G k := by
  rw [search_exact (R := nonarcPath G) G k (k+1) (closure_closed _) (fun _ _ a => .single a) (by omega),
    accepts_iff]

end FitchCompletion
