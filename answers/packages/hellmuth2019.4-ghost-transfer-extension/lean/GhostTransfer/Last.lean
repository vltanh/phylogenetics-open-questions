module

public import GhostTransfer.Criterion

set_option autoImplicit false

@[expose] public section

namespace GhostTransfer
noncomputable section
open scoped Classical
open Finset
variable {S W : Type} [Fintype S] [Fintype W] {N : Host W S}

namespace Host

theorem Regular.endpoints (ok : N.Regular) : N.Endpoints :=
  ⟨ok.ends,ok.labels,fun s => ⟨(ok.tips s).1,(ok.tips s).2.2⟩⟩

omit [Fintype W] in
theorem sole_out {x : W} {s : S} (h : x ∈ N.sole s) :
    x ∈ N.nodes ∧ N.path x (N.tip s) ∧ ∀ t, N.path x (N.tip t) → t = s := mem_filter.mp h

theorem sole_tip (ok : N.Endpoints) (s : S) : N.tip s ∈ N.sole s := by
  refine mem_filter.mpr ⟨(ok.tips s).1,.refl,?_⟩
  intro t p
  rcases Relation.ReflTransGen.cases_head p with e|⟨y,h,_⟩
  · exact ok.labels e.symm
  · have hy : y ∈ N.nexts (N.tip s) := mem_filter.mpr ⟨mem_univ _,h⟩
    rw [(ok.tips s).2] at hy
    exact (notMem_empty _ hy).elim

omit [Fintype W] in
theorem sole_unique {x : W} {s t : S} (h : x ∈ N.sole s) (e : x ∈ N.sole t) :
    s = t := (sole_out e).2.2 s (sole_out h).2.1

theorem before_sole (ok : N.Endpoints) {z : W} {s : S} (p : N.path z (N.tip s))
    (out : z ∉ N.sole s) :
    ∃ x y, N.path z x ∧ x ∉ N.sole s ∧ N.edge x y ∧ y ∈ N.sole s := by
  suffices aux : ∀ {v}, N.path z v → v ∈ N.sole s →
      ∃ x y, N.path z x ∧ x ∉ N.sole s ∧ N.edge x y ∧ y ∈ N.sole s from
    aux p (sole_tip ok s)
  intro v q m
  induction q with
  | refl => exact (out m).elim
  | @tail x y hp e ih =>
    by_cases b : x ∈ N.sole s
    · exact ih b
    · exact ⟨x,y,hp,b,e,m⟩

theorem internal_sources (ok : N.Endpoints) (s : S) :
    (N.sole s).erase (N.tip s) ⊆ (N.sole s).biUnion N.prev := by
  intro x hx
  obtain ⟨ne,m⟩ := mem_erase.mp hx
  obtain ⟨_,p,unique⟩ := sole_out m
  rcases Relation.ReflTransGen.cases_head p with e|⟨y,h,q⟩
  · exact (ne e).elim
  · refine mem_biUnion.mpr ⟨y,mem_filter.mpr ⟨(ok.ends _ _ h).2,q,?_⟩,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    exact fun t ht => unique t (ht.head h)

/-- `lem:cut` The number of outside predecessors of a single-species region is at most its excess plus one. -/
theorem cut_bound (N : Host W S) (ok : N.Endpoints) (s : S) (T : Finset W)
    (disj : Disjoint T (N.sole s)) (sub : T ⊆ (N.sole s).biUnion N.prev) :
    T.card - 1 ≤ N.contribution s := by
  have d : Disjoint T ((N.sole s).erase (N.tip s)) :=
    disj.mono_right (erase_subset _ _)
  have count : T.card + ((N.sole s).erase (N.tip s)).card ≤
      N.contribution s + (N.sole s).card := by
    rw [← card_union_of_disjoint d]
    calc
      _ ≤ ((N.sole s).biUnion N.prev).card :=
        card_le_card (union_subset sub (internal_sources ok s))
      _ ≤ ∑ x ∈ N.sole s, (N.prev x).card := card_biUnion_le
      _ ≤ ∑ x ∈ N.sole s, ((N.prev x).card - 1 + 1) :=
        sum_le_sum fun x _ => by omega
      _ = _ := by simp [sum_add_distrib,contribution]
  have h := card_erase_add_one (sole_tip ok s)
  omega

end Host

end
end GhostTransfer
