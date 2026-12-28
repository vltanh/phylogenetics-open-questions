module

public import SplitTest.Intervals
public import SplitTest.BoundedSample

@[expose] public section

noncomputable section
namespace SplitTest
open Finset
open scoped Classical BigOperators

variable {A T : Type} [Fintype A] {p : A → ℝ} {X : A → Table T}

theorem table_tails {I : Type} [Fintype I] (e : I → T × T)
    {n : ℕ} (hn : 0 < n) (law : Law p) (b : Bounded X) {r : ℝ} (hr : 0 ≤ r) :
    chance (iid n p) (fun x => ∃ i,
      r < |observed X x (e i).1 (e i).2 - meanTable p X (e i).1 (e i).2|) ≤
        Fintype.card I * (2 * tail n r) := by
  let event (i : I) (x : Fin n → A) :=
    r < |observed X x (e i).1 (e i).2 - meanTable p X (e i).1 (e i).2|
  have aux (i : I) (_ : i ∈ univ) : chance (iid n p) (event i) ≤ 2 * tail n r :=
    two_tails n hn law (fun a => b a (e i).1 (e i).2) hr
  exact ((law.sample n).union event).trans ((sum_le_sum aux).trans_eq
    (by simp [nsmul_eq_mul]))

theorem scan_level [Fintype T] (n : ℕ) (hn : 0 < n) (law : Law p)
    (b : Bounded X) (unit : UnitTable (meanTable p X)) (tie : Ties (meanTable p X))
    {r : ℝ} (hr : 0 ≤ r) :
    chance (iid n p) (scan X r) ≤ 2 * (Fintype.card T : ℝ)^2 * tail n r := by
  have t := table_tails (fun e : T × T => e) hn law b hr
  rw [Fintype.card_prod,Nat.cast_mul] at t
  refine le_trans ((law.sample n).subset ?_) (t.trans_eq (by ring))
  rintro x ⟨a,b,c,d,h,s⟩
  by_contra! h'
  exact covered unit tie r (fun i j => h' (i,j)) a b c d h s

theorem scan_miss (n : ℕ) (hn : 0 < n) (law : Law p)
    (b : Bounded X) (unit : UnitTable (meanTable p X)) {i j k l : T} {δ : ℝ}
    (gap : Margin (meanTable p X) i j k l δ) {r u : ℝ} (hr : 0 ≤ r)
    (hu : 0 ≤ u) (big : 4 * (r+u) < δ) :
    chance (iid n p) (fun x => ¬scan X r x) ≤ 12 * tail n u := by
  let e : Fin 6 → T × T := ![(i,j),(k,l),(i,k),(j,l),(i,l),(j,k)]
  have t := table_tails e hn law b hu
  rw [Fintype.card_fin] at t
  refine le_trans ((law.sample n).subset ?_) (t.trans_eq (by push_cast; ring))
  intro x missed
  by_contra! h
  exact missed ⟨i,j,k,l,gap.1,definitely_separated unit gap hr hu big
    (h 0) (h 1) (h 2) (h 3) (h 4) (h 5)⟩

end SplitTest
