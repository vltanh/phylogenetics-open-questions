module

public import BlockParsimony.Passage
public import BlockParsimony.Windows
public import BlockParsimony.Branch

set_option autoImplicit false

@[expose] public section

namespace BlockParsimony

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

variable {V A I B R : Type} {g : Net V} {vs : List V} {P : Partition V B}
variable {k : ℕ} {fixed : V → Prop} [Nonempty A] [Fintype I]

theorem decision {l : List (Piece V)} (h : g.Ordered (layout l)) (hc : Piece.legal g l)
    (w : I → ℕ) (order : List I) (ho : order.Nodup) (ht : ∀ i, i ∈ order)
    (K : ℕ) (L : V → (I → A) → Prop) :
    words g l w order (observe g K L) ≤ K ↔
    ∃ s X, respects (layout l) L X ∧ energy g (distance w) (layout l).toFinset s X ≤ K := by
  rw [words_exact h hc w order ho ht]
  simp only [optimum,mn_iff,ward _ _ _ _ _ _ _ h]

theorem opt_decides (g : Net V) (vs : List V) (w : I → ℕ) (fixed : V → Prop)
    (X : V → I → A) (K : ℕ) :
    BlockOpt g (distance w) vs.toFinset fixed X ≤ K ↔
      ∃ s Y, agrees fixed X Y ∧ energy g (distance w) vs.toFinset s Y ≤ K := by
  simp only [BlockOpt,mn_iff]
  constructor
  · rintro ⟨s,Y,h⟩
    exact ⟨s,_,fun v hv => by simp [patch,hv],h⟩
  · rintro ⟨s,Y,ha,h⟩
    have e : patch fixed X Y = Y := by
      funext v
      by_cases hv : fixed v <;> simp [patch,hv];exact ha v hv
    exact ⟨s,Y,by rwa [e]⟩

omit [Nonempty A] in
theorem choose_branch [Fintype R] {d : R → A → A → ℕ} {X : R → V → A}
    {l : List (Piece V)} (h : g.Ordered (layout l)) (hc : Piece.legal g l)
    (hd : 0 < discord g (layout l).toFinset d X) :
    ∃ v ∈ layout l, (∀ b, (force g v b).Ordered (layout l) ∧ Piece.legal (force g v b) l ∧
      retics (force g v b) (layout l) + 1 = retics g (layout l)) ∧
      0 < tension g d X v := by
  obtain ⟨v,hv,hr,he⟩ := discord_vertex hd
  exact ⟨v,List.mem_toFinset.mp hv,fun b =>
    ⟨force_order h v b,force_plan hc v b,force_count (List.mem_toFinset.mp hv) hr b⟩,he⟩

theorem scheme [Fintype B] [Fintype V] (H : Binary P g vs k fixed) (a : ℕ) :
    let h := scale k * (2*a+1)
    ∃ p : Plan V (Fin h) (B × Finset V), p.sparse vs.toFinset ∧ Fit p g vs.toFinset k h ∧
    ∀ (w : I → ℕ) (s : Switch V) (X : V → I → A),
      let b := improve g p vs fixed w s X
      agrees fixed X b.2 ∧ energy g (distance w) vs.toFinset b.1 b.2 ≤
        energy g (distance w) vs.toFinset s X ∧
      a * energy g (distance w) vs.toFinset b.1 b.2 ≤
        (a+1) * BlockOpt g (distance w) vs.toFinset fixed X := by
  intro h
  obtain ⟨p,hs,hf⟩ := H.partition h
  exact ⟨p,hs,hf,fun w s X => approximate H.toNormal hs hf.1 w s X a (by simp [h])⟩

end
end BlockParsimony
