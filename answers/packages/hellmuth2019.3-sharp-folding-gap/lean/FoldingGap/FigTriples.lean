module

public import FoldingGap.FigResult
public import FoldingGap.Certificate
public import FoldingGap.Displays

@[expose] public section

noncomputable section
namespace FoldingGap
open Finset
open scoped Classical BigOperators

namespace Figure


variable {V : Type} [Fintype V] {N : Graph V Tax}

theorem spans : Spans requests := by
  intro U closed a b c p h x
  have abc := closed 0 1 2 (by unfold requests; decide)
  have abd := closed 0 1 3 (by unfold requests; decide)
  have bde := closed 1 3 4 (by unfold requests; decide)
  have base (x : U 0) (y : U 1) : ∀ a, U a := by
    have c := abc.1 ⟨x,y⟩
    have d := abd.1 ⟨x,y⟩
    have e := bde.1 ⟨y,d⟩
    intro k
    fin_cases k <;> assumption
  have propagate (a b c : Tax) (l : requests a b c)
      (f : U a → U b → ∀ k, U k) : U b → U c → ∀ k, U k :=
    fun y z => f ((closed _ _ _ l).2.1 ⟨y,z⟩) y
  have bc := propagate 0 1 2 (by unfold requests; decide) base
  have bd := propagate 0 1 3 (by unfold requests; decide) base
  have cd := propagate 1 2 3 (by unfold requests; decide) bc
  have de := propagate 1 3 4 (by unfold requests; decide) bd
  simp only [requests,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at p
  rcases p with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    rcases h with ⟨m,n⟩|⟨m,n⟩
  all_goals first
    | exact base m n x | exact bc m n x | exact bd m n x
    | exact cd m n x | exact de m n x

theorem inconsistent : ¬ ExactOne requests := by
  rintro ⟨X,_,eq⟩
  have := eq 0 1 2 (by unfold requests; decide)
  have := eq 0 1 3 (by unfold requests; decide)
  have := eq 1 2 3 (by unfold requests; decide)
  have := eq 1 3 4 (by unfold requests; decide)
  have := eq 2 3 4 (by unfold requests; decide)
  omega

theorem require_two (ok : Multi N) (display : Covers input N) : 2 ≤ level N := by
  by_contra h
  have requests_in : ∀ a b c, requests a b c →
      input.informative a b c ∧ input.informative b c a := by
    intro a b c req
    simp only [requests,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at req
    rcases req with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
      constructor <;> simp only [Gene.informative,Three,input] <;> decide
  have req : RealizesConflicts N requests := fun a b c p =>
    ⟨display _ _ _ (requests_in a b c p).1, display _ _ _ (requests_in a b c p).2⟩
  exact inconsistent (level_one_test ok req spans (by omega))

theorem display_optimum :
    Covers input input.network ∧ level input.network = 2 ∧ hybrids input.network = 2 ∧
    excess input.network = 2 ∧
    ∀ (W : Type) [Fintype W] (M : Graph W Tax), Multi M → Covers input M →
      2 ≤ level M ∧ 2 ≤ hybrids M ∧ 2 ≤ excess M := by
  refine ⟨good.covers,block,shape.1,shape.2.1,?_⟩
  intro W inst M ok r
  have p := require_two ok r
  have q := p.trans (Valid.upper_level M)
  exact ⟨p,q,q.trans (Valid.mass M)⟩


end Figure

end FoldingGap
