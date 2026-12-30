module

public import SplitTest.Products

@[expose] public section

noncomputable section
namespace SplitTest
open Finset
open scoped Classical BigOperators

variable {T I : Type} [Fintype I] {S : I → T → Bool} {q : I → ℝ}
  {a b c d : T} {i j : I}

theorem tree_ties (h : Regular q) (tree : TreeCuts S q) : Ties (signal S q) := by
  intro a b c d dist
  by_cases resolved : ∃ i, q i < 1 ∧ Groups (S i) a c b d
  · obtain ⟨i,t,g⟩ := resolved
    have absent (j) (u : q j < 1) : ¬Groups (S j) a d b c :=
      fun k => tree i j t u ⟨a,b,c,d,dist,g,k⟩
    right
    rw [signal_symm S q c d]
    exact signal_order h absent
  push Not at resolved
  exact .inl (signal_order h resolved)

theorem signal_margin (h : Regular q) (weak : WeakCuts S q)
    (dist : Four a b c d) (x : Groups (S i) a c b d) (y : Groups (S j) a d b c)
    (lo : q i < 1) (hi : q j < 1) {w ρ : ℝ} (hw : 0 ≤ w) (hp : 0 ≤ ρ)
    (u : q i^2 + w ≤ 1) (v : q j^2 + w ≤ 1) (all : ∀ s t, ρ ≤ signal S q s t) :
    Margin (signal S q) a b c d (w * ρ^2) := by
  have no (k) (t : q k < 1) := weak a b c d dist i j k lo hi t x y
  have left := signal_gain h x no
  have right := signal_gain h y (fun k t f => no k t f.reverse_last)
  rw [signal_symm S q d c] at right
  have step (s t e f) (l : ℝ) (small : l^2 + w ≤ 1)
      (bnd : signal S q a b * signal S q c d ≤ l^2 * (signal S q s t * signal S q e f)) :
      signal S q a b * signal S q c d + w * ρ^2 ≤ signal S q s t * signal S q e f := by
    have p := mul_le_mul (all s t) (all e f) hp (hp.trans (all s t))
    nlinarith [mul_le_mul_of_nonneg_left p hw,mul_le_mul_of_nonneg_right small
      (mul_nonneg (hp.trans (all s t)) (hp.trans (all e f)))]
  exact ⟨dist,step _ _ _ _ _ u left,step _ _ _ _ _ v right⟩

theorem ties_iff_tree (h : Regular q) (weak : WeakCuts S q) (pos : ∀ i, 0 < q i) :
    Ties (signal S q) ↔ TreeCuts S q := by
  refine ⟨?_,tree_ties h⟩
  rintro tie i j lo hi ⟨a,b,c,d,dist,x,y⟩
  have no (k) (t : q k < 1) := weak a b c d dist i j k lo hi t x y
  have left := signal_gain h x no
  have right := signal_gain h y (fun k t f => no k t f.reverse_last)
  rw [signal_symm S q d c] at right
  have plus (s t) : 0 < signal S q s t := by
    apply prod_pos
    intro e _
    unfold cutFactor
    split
    · exact one_pos
    · exact pos e
  have strict (s t e f) (l : I) (small : q l < 1) :
      q l ^ 2 * (signal S q s t * signal S q e f) < signal S q s t * signal S q e f :=
    mul_lt_of_lt_one_left (mul_pos (plus _ _) (plus _ _)) (by nlinarith [pos l])
  exact (tie _ _ _ _ dist).elim
    (fun g => (strict _ _ _ _ i lo).not_ge (g.trans left))
    (fun g => (strict _ _ _ _ j hi).not_ge (g.trans right))

end SplitTest
