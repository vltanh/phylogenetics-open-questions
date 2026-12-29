module

public import QuartetOracle.Projection
public import QuartetOracle.Cuts
public import QuartetOracle.Reach

@[expose] public section

namespace QuartetOracle

open Finset

theorem pockets_criterion {V : Type} [DecidableEq V] [Fintype V]
    (G : Marked V) (conn : threeConnected G) :
    thinPockets G ↔ protectedCuts G ∧ ¬ ∃ v, commonVertex G v := by
  rw [thin_iff_guarded G conn]
  constructor
  · intro guard
    constructor
    · intro S h h' size
      apply guard S h _ size
      rintro rfl
      simp at h'
    rintro ⟨v,h⟩
    let S := ({v} : Finset V)ᶜ
    have sub : G.adj v ⊆ S := by
      intro x hx
      simp only [S, mem_compl, mem_singleton]
      exact fun e => G.proper v (e ▸ hx)
    have big : 2 ≤ S.card := by
      have := card_le_card sub
      rw [G.cubic] at this
      omega
    have ne : S ≠ univ := by
      intro eq
      have : v ∈ S := eq.symm ▸ mem_univ _
      simp [S] at this
    have cut : (shoreEdges G S).card = 3 := by
      rw [opposite_cut, shoreEdges, singleton_biUnion, card_image_of_injective]
      · rw [sdiff_eq_self_of_disjoint, G.cubic]
        simpa using G.proper v
      exact fun x y h => (Prod.mk.inj h).2
    obtain ⟨x, hx, y, hy, e, i, p⟩ := guard S big ne cut
    rcases h x y i e p with rfl | rfl
    · simp [S] at hx
    · simp [S] at hy
  exact fun ⟨cuts, fan⟩ => no_fan_guard G cuts fan

theorem maximal_extension {U : Type} [Finite U]
    (E : Graph U) (simple : simpleGraphRel E) (a b c d : U) :
    ¬Quartet E a b c d ↔ ∃ F, E ≤ F ∧ maximalFailure F a b c d := by
  constructor
  · intro neg
    let A := {F : Graph U | E ≤ F ∧ simpleGraphRel F ∧ ¬Quartet F a b c d}
    obtain ⟨F, ⟨sub, s, h⟩, max⟩ :=
      (Set.toFinite A).exists_maximal ⟨E, le_rfl, simple, neg⟩
    exact ⟨F, sub, s, h, fun R t e r => max ⟨sub.trans e, t, r⟩ e⟩
  · rintro ⟨F, sub, _, h, _⟩ ⟨P,r,s⟩
    exact h ⟨P, r.map id P (fun _ h => h) sub, s.map id (fun x => ¬P x) (fun _ h => h) sub⟩

theorem obstruction {V : Type} [DecidableEq V] [Fintype V]
    (G : Marked V) (thin : thinPockets G) (E : Graph (Sum V (Fin 4)))
    (simple : simpleGraphRel E) (inc : extension G E) :
    ¬Quartet E (.inr 0) (.inr 1) (.inr 2) (.inr 3) ↔
      ∃ F, E ≤ F ∧ maximalFailure F (.inr 0) (.inr 1) (.inr 2) (.inr 3) ∧
        ∀ S T, exposed F S T → T.card ≤ 3 → S.card ≤ 1 := by
  rw [maximal_extension E simple]
  constructor
  · rintro ⟨F, sub, max⟩
    exact ⟨F, sub, max, small_filler thin F (fun x y h => sub _ _ (inc x y h))⟩
  exact fun ⟨F, sub, max, _⟩ => ⟨F, sub, max⟩

end QuartetOracle
