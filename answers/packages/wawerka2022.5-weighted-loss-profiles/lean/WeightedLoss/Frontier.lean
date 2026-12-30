module
public import WeightedLoss.Disputes
public import WeightedLoss.Profiles

@[expose] public section
namespace WeightedLoss

theorem pareto_below {S : Set Score} {p : Score} (e : p ∈ S) :
    ∃ q ∈ pareto S, q.1 ≤ p.1 ∧ q.2 ≤ p.2 := by
  classical
  let P := fun n : ℕ => ∃ q ∈ S, q.1 ≤ p.1 ∧ q.2 ≤ p.2 ∧ q.1 + q.2 = n
  have ex : ∃ n, P n := ⟨_,p,e,le_rfl,le_rfl,rfl⟩
  obtain ⟨q,hq,a,b,c⟩ := Nat.find_spec ex
  refine ⟨q,⟨hq,?_⟩,a,b⟩
  intro r hr d f
  have ub : Nat.find ex ≤ r.1 + r.2 :=
    Nat.find_min' ex ⟨r,hr,d.trans a,f.trans b,rfl⟩
  exact Prod.ext (by omega) (by omega)

lemma pareto_eq {A B : Set Score} (inc : pareto A ⊆ B)
    (le : ∀ p ∈ B, ∃ q ∈ A, q.1 ≤ p.1 ∧ q.2 ≤ p.2) : pareto A = pareto B := by
  ext p
  constructor
  · intro hp
    refine ⟨inc hp,?_⟩
    intro q hq u v
    obtain ⟨r,hr,a,b⟩ := le q hq
    have := hp.2 r hr (a.trans u) (b.trans v)
    subst r
    exact Prod.ext (le_antisymm u a) (le_antisymm v b)
  · intro hp
    obtain ⟨q,hq,a,b⟩ := le p hp.1
    obtain ⟨r,hr,c,d⟩ := pareto_below hq
    exact hp.2 r (inc hr) (c.trans a) (d.trans b) ▸ hr

theorem frontier_union (A B : Set Score) :
    pareto (pareto A ∪ pareto B) = pareto (A ∪ B) := by
  symm
  apply pareto_eq
  · rintro p ⟨(hp|hp),h⟩
    · exact Or.inl ⟨hp,fun q hq => h q (Or.inl hq)⟩
    · exact Or.inr ⟨hp,fun q hq => h q (Or.inr hq)⟩
  · rintro p (hp|hp)
    · exact ⟨p,Or.inl hp.1,le_rfl,le_rfl⟩
    · exact ⟨p,Or.inr hp.1,le_rfl,le_rfl⟩

theorem frontier_profile (A : Set Score) : pareto (profile A) = pareto A := by
  symm
  apply pareto_eq
  · intro p hp
    refine ⟨hp.1,?_⟩
    intro q hq he
    by_contra! h
    exact h.ne (congrArg Prod.snd (hp.2 q hq he.le h.le))
  · exact fun p hp => ⟨p,hp.1,le_rfl,le_rfl⟩

theorem ready_exact {g : Gene} {h : Host} (e : Ready g h) :
    pareto (relaxed g h) = pareto (displayed g h) := by
  apply pareto_eq
  · intro p hp
    obtain ⟨xs,hx,ok⟩ := e p hp
    obtain ⟨θ,ht⟩ := (consistent_iff xs).mp ok
    exact ⟨θ,supports_realized hx θ ht⟩
  · intro p hp
    obtain ⟨q,hq,u,v⟩ := displayed_bound hp
    exact ⟨q,hq,u.le,v⟩

end WeightedLoss
