import BlockParsimony.Solution

set_option autoImplicit false

namespace BlockParsimony
open scoped Classical

variable {V A I B : Type} [Fintype I] [Nonempty A]
variable {g : Net V} {P : Partition V B} {vs : List V} {k : ℕ}

example (l : List (Piece V)) (ho : g.Ordered (layout l)) (hc : Piece.legal g l)
    (w : I → ℕ) (order : List I) (hn : order.Nodup) (ha : ∀ i, i ∈ order)
    (allow : V → (I → A) → Prop) (K : ℕ) :
    words g l w order (observe g K allow) ≤ K ↔
      ∃ (s : V → Bool) (X : V → I → A), (∀ v ∈ layout l, allow v (X v)) ∧
        ∑ v ∈ (layout l).toFinset, arc g (distance w) s X v ≤ K :=
  BlockParsimonyChallenge.block_threshold ho hc w order hn ha K allow

example [Fintype B] [Fintype V] (fixed : V → Prop) (H : Binary P g vs k fixed)
    (a : ℕ) (s : V → Bool) (X : V → I → A) (w : I → ℕ) :
    ∃ (t : V → Bool) (Y : V → I → A), (∀ v, fixed v → X v = Y v) ∧
      a * (∑ v ∈ vs.toFinset, arc g (distance w) t Y v) ≤
        (a+1) * BlockOpt g (distance w) vs.toFinset fixed X := by
  obtain ⟨p,_,_,hr⟩ := BlockParsimonyChallenge.block_scheme (A:=A) (I:=I) H a
  exact ⟨_,_,(hr w s X).1,(hr w s X).2.2⟩

end BlockParsimony
