module
public import AttachmentPairs.Results
public section

namespace AttachmentPairsChallenge
open AttachmentPairs

theorem cut_forest_order (N : Network) (M : Taxa) (hn : rootsAt N) (hm : M ⊆ N.vertices) :
    ∃ order : List Nat, order.Nodup ∧ order.toFinset = M ∧
      ∀ F, N.switch F → ∀ v ∈ N.vertices, descendantRuns F v order ≤ rank N+1 :=
  AttachmentPairs.cut_forest_order N M hn hm

theorem attachment_union (N : Network) (p q h x : Nat) (i : Fin 3) (f : Fin 3 → Nat)
    (hn : rootsAt N) (hp : p ∈ N.vertices) (hq : q ∈ N.vertices)
    (hh : h ∉ N.vertices) (hx : x ∉ N.vertices) (hd : h ≠ x)
    (ho : ∀ j, j ≠ i → f j ∈ N.vertices)
    (hmark : ∀ j, j ≠ i → f j ≠ p ∧ f j ≠ q) :
    displayAt (linkProbes N p q h x) (Function.update f i x) ↔
      displayAt N (Function.update f i p) ∨ displayAt N (Function.update f i q) :=
  AttachmentPairs.attachment_union N p q h x i f hn hp hq hh hx hd ho hmark

theorem dense_level_two_time :
    ∃ (prog : List Instr) (c b : Nat), ∀ n : Nat, 1 ≤ n → ∀ P : Profile,
      dense (Finset.range n) P → captures n P
        ((step prog ((n+2)^b))^[c*(n+1)^5] (input n P)) :=
  AttachmentPairs.dense_level_two_time

theorem cubic_pivotal_cells (k : Nat) (hk : 2 ≤ k) :
    ∃ C n₀ : Nat, ∀ n : Nat, n₀ ≤ n → ∃ P : Profile,
      dense (Finset.range n) P ∧ (∃ N, fits (Finset.range n) k P N) ∧
      n^3 ≤ C * (pivotal (Finset.range n) k P).card :=
  AttachmentPairs.cubic_pivotal_cells k hk

end AttachmentPairsChallenge
