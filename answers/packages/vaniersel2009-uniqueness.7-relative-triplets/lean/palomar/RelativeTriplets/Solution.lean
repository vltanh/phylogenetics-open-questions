module

public import RelativeTriplets.Results

@[expose] public section

namespace RelativeTripletsChallenge
open RelativeTriplets Finset
open scoped Classical BigOperators Topology

theorem piece_composition {s h : ℕ} (A : Automaton s) (marks : ℕ → Fin 4)
    (trees : Fin h → Term) (piece : Piece h) :
    A.run marks (piece.plug trees) = piece.run A marks (fun i => A.run marks (trees i)) :=
  RelativeTriplets.piece_composition A marks trees piece

theorem marked_replacement {s h : ℕ} (A : Automaton s) (piece : Piece h)
    (x y : ℕ) (i : Fin 3) (before after : Fin h → Fin s)
    (ht : piece.markedType A x = piece.markedType A y) (hs : before = after) :
    piece.run A (fun id => if id = x then i.succ else 0) before =
      piece.run A (fun id => if id = y then i.succ else 0) after :=
  RelativeTriplets.marked_replacement A piece x y i before after ht hs

theorem marked_type_bound (s h : ℕ) (hs : 0 < s) (hh : h ≤ 2) :
    Fintype.card (MarkedType s h) ≤ s ^ (3 * max 1 (s ^ 2)) :=
  RelativeTriplets.marked_type_bound s h hs hh

theorem sampler_orthogonality (p : ℕ) [Fact p.Prime] (a : ZMod p) (x : Vec p)
    (ha : a ≠ 0) (hx : x ≠ 0) :
    (∑ y : Vec p, ZMod.stdAddChar (a * ∑ j, x j * y j)) = 0 :=
  RelativeTriplets.sampler_orthogonality p a x ha hx

theorem sampler_rows (p : ℕ) [Fact p.Prime] (a : ZMod p) (ha : a ≠ 0) (x x' : Vec p) :
    (∑ y : Vec p, ZMod.stdAddChar (a * ∑ j, x j * y j) *
      ZMod.stdAddChar (-(a * ∑ j, x' j * y j))) =
        if x = x' then (p : ℂ)^4 else 0 :=
  RelativeTriplets.sampler_rows p a ha x x'

theorem sampler_rounding (p : ℕ) (hp : 0 < p) (w : ℝ) (hw : 0 ≤ w) :
    |(⌊(p : ℝ) * w⌋₊ : ℝ) / p - w| ≤ 1 / p :=
  RelativeTriplets.sampler_rounding p hp w hw

theorem normalized_sampler (A B S W e : ℝ) (he : 0 < e ∧ e < 1)
    (hw : 1 ≤ W) (hs : 0 ≤ S ∧ S ≤ W)
    (hscore : |A-S| ≤ e/8) (hsize : |B-W| ≤ e/50) :
    0 < B ∧ |A/B-S/W| < e :=
  RelativeTriplets.normalized_sampler A B S W e he hw hs hscore hsize

theorem relative_gap (tau rho : ℝ) (ht : 0 ≤ tau) (hr : tau < rho) :
    ∃ e : ℝ, 0 < e ∧ e < 1 ∧ tau+e < rho*(1-e) :=
  RelativeTriplets.relative_gap tau rho ht hr

end RelativeTripletsChallenge
