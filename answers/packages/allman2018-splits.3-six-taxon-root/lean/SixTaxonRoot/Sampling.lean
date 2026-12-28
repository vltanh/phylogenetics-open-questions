module

public import SixTaxonRoot.Means
public import SixTaxonRoot.Main

@[expose] public section

noncomputable section
namespace SixTaxonRoot
open Finset
open scoped Classical

theorem contrast_tail {A : Type} [Fintype A] (p : A → ℝ) (S : A → Finset ℕ)
    (law : Law p) (comp : ∀ a, Compatible (S a)) (d : SplitData) (hm : Marginals p S d)
    (i j : Fin 3) (n : ℕ) (hn : 0 < n) (r : ℝ) (hr : 0 ≤ r) :
    chance (iid n p) (fun sample =>
      dataScore d i - dataScore d j + r ≤
        estimate (fun a => pooledScore (S a) i) sample -
        estimate (fun a => pooledScore (S a) j) sample) ≤ Real.exp (-2 * n * r^2 / 9) := by
  let f := fun a => (2 / 3 : ℝ) * (pooledScore (S a) i - pooledScore (S a) j)
  have ran : ∀ a, f a ∈ Set.Icc (-1 : ℝ) 1 := by
    intro a
    obtain ⟨lb,ub⟩ := abs_le.mp (pooled_range _ (comp a) i j)
    unfold f
    constructor <;> linarith
  have hf : avg p f = 2 / 3 * (dataScore d i - dataScore d j) := by
    unfold f
    rw [avg_mul, avg_sub, pooled_mean p S d hm, pooled_mean p S d hm]
  have he (x : Fin n → A) : estimate f x =
      2 / 3 * (estimate (fun a => pooledScore (S a) i) x -
        estimate (fun a => pooledScore (S a) j) x) := by
    unfold f estimate
    rw [← mul_sum, sum_sub_distrib]
    ring
  have bound := law.upper ran n hn (show 0 ≤ 2 / 3 * r by positivity)
  rw [tail, show -(n : ℝ) * (2 / 3 * r)^2 / 2 = -2 * n * r^2 / 9 by ring] at bound
  refine le_trans ((law.sample n).subset ?_) bound
  intro sample h
  rw [he, hf]
  linarith

theorem pooled_root_error {A : Type} [Fintype A] (p : A → ℝ) (S : A → Finset ℕ)
    (law : Law p) (comp : ∀ a, Compatible (S a)) (root : Fin 3) (x y z w : ℝ)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (hz : 0 ≤ z) (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (hm : Marginals p S (rootedData root x y z w)) (n : ℕ) (hn : 0 < n)
    (b : ℝ) (hb : 0 ≤ b) :
    chance (iid n p) (rootMiss S root b) ≤ 2 * Real.exp (-2 * n * (margin x y z w + b)^2 / 9) := by
  have hmargin : 0 ≤ margin x y z w := by
    unfold margin
    have h : 0 ≤ 1 - w ^ 2 := by nlinarith
    positivity
  let ev := fun (i : Fin 3) (s : Fin n → A) =>
    estimate (fun a => pooledScore (S a) root) s + b ≤ estimate (fun a => pooledScore (S a) i) s
  have bound (i : Fin 3) (hi : i ≠ root) :
      chance (iid n p) (ev i) ≤ Real.exp (-2 * n * (margin x y z w + b)^2 / 9) := by
    refine le_trans ((law.sample n).subset ?_)
      (contrast_tail p S law comp _ hm i root n hn _ (add_nonneg hmargin hb))
    intro sample h
    unfold ev at h
    linarith [rooted_data_margin root i x y z w hx hx1 hy hy1 hz hw hw1 hi]
  obtain ⟨i,j,hi,hj,cover⟩ :
      ∃ i j : Fin 3, i ≠ root ∧ j ≠ root ∧ ∀ k, k ≠ root → k = i ∨ k = j := by
    fin_cases root <;> decide
  rw [two_mul]
  refine le_trans ((law.sample n).subset ?_) (((law.sample n).either (ev i) (ev j)).trans
    (add_le_add (bound i hi) (bound j hj)))
  rintro sample ⟨k,hk,h⟩
  rcases cover k hk with rfl | rfl
  · exact Or.inl h
  · exact Or.inr h

end SixTaxonRoot
