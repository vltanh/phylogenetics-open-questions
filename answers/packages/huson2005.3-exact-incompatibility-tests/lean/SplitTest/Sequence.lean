module

public import SplitTest.EqualInput
public import SplitTest.FourPoint
public import SplitTest.Threshold

@[expose] public section

noncomputable section
namespace SplitTest
open Finset
open scoped Classical BigOperators

variable {I T : Type} [Fintype I] [DecidableEq I] [Fintype T] {S : I → T → Bool}
  {q : I → ℝ} {n : ℕ} {α β : ℝ}

theorem tree_level (G : Type) [Fintype G] [AddCommGroup G] [Nontrivial G] [Nonempty T]
    (hn : 0 < n) (ha : 0 < α) (h : Regular q) (tree : TreeCuts S q) :
    chance (iid n (mutations G q))
      (scan (scores G S) (radius n (2 * (Fintype.card T : ℝ)^2) α)) ≤ α := by
  apply level_for hn ha (mutation_law h) (scores_bounded _)
  · rw [score_mean G h]
    exact unit_signal h _
  · rw [score_mean G h]
    exact tree_ties h tree

theorem split_power (G : Type) [Fintype G] [AddCommGroup G] [Nontrivial G]
    (hn : 0 < n) (hb : 0 < β) (h : Regular q) (weak : WeakCuts S q)
    {a b c d : T} {i j : I} (dist : Four a b c d)
    (x : Groups (S i) a c b d) (y : Groups (S j) a d b c)
    {w ρ : ℝ} (hw : 0 < w) (hp : 0 < ρ) (u : q i^2 + w ≤ 1) (v : q j^2 + w ≤ 1)
    (low : ∀ s t, ρ ≤ signal S q s t)
    (enough : budget (Fintype.card T) (w * ρ^2) α β ≤ n) :
    chance (iid n (mutations G q))
      (fun x => ¬scan (scores G S) (radius n (2 * (Fintype.card T : ℝ)^2) α) x) ≤ β := by
  have gap := signal_margin h weak dist x y (by nlinarith) (by nlinarith) hw.le hp.le u v low
  rw [← score_mean G h] at gap
  apply power_for hn hb (by positivity) (mutation_law h) (scores_bounded _) _ gap enough
  rw [score_mean G h]
  exact unit_signal h _

end SplitTest
