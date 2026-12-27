module

public import InversionMoments.SparseRiskDefs
public import InversionMoments.SparsePairs
public import InversionMoments.SparseEdits

open scoped Classical

public section

namespace InversionMoments

open Finset

variable {n L m : ℕ}

private theorem crowd_cast {a b : ℕ} (e : a = b) (x : Fin a → Fin n)
    (y : Fin b → Fin n) (h : ∀ i, x i = y (i.cast e)) :
    (crowded L x).card = (crowded L y).card := by
  subst b
  have p : x=y := funext h
  rw [p]

theorem orbit_gap (n L : ℕ) (hn : 2 ≤ n) (hp : 0 < L) (hl : L ≤ n)
    (pi : Fin L → ℝ) (p : ∀ i, 0 < pi i) (hpi : exposure pi = 1)
    (C : ℝ) (hc : 0 ≤ C) (c : ∀ i, -Real.log (pi i) ≤ C)
    (X : Order n) (v : isOrder X) (h : History n L)
    (d : ℝ) (b : orbitBest pi X (applyHistory X h) d) :
    |d/Real.log n - (h.length : ℝ)| ≤
      h.length * C / Real.log n + ((h.length:ℝ)^2 * (2 * L / n) + (crowded L (starts h)).card) := by
  have a : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have k : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have y := cost_floor n L hn pi (fun i => (p i).le)
  have z : 0 ≤ d := by
    obtain ⟨g,u,_,rfl⟩ := b.1
    exact le_trans (by positivity) (y g u)
  obtain ⟨u,j⟩ := history_cost_upper hn pi p hpi C c h
  have t := (b.2 h u (self_joins h X)).trans j
  apply abs_le.mpr
  constructor
  · have bot : (h.length:ℝ) - d / Real.log n ≤
        (h.length:ℝ)^2 * (2 * L / n) + (crowded L (starts h)).card := by
      by_cases s : 2 * (h.length * L) ≤ n
      · obtain ⟨g,u,r,rfl⟩ := b.1
        have q : (h.length:ℝ) ≤ (g.length:ℝ) + (crowded L (starts h)).card :=
          by exact_mod_cast isolated_lower n L hp hl X v h g s r
        have f := (le_div_iff₀ a).mpr (y g u)
        linarith [show 0 ≤ (h.length:ℝ)^2 * (2 * L / n) by positivity]
      have q : (n:ℝ) ≤ 2 * ((h.length:ℝ)*L) := by
        exact_mod_cast le_of_not_ge s
      have r : (h.length:ℝ) ≤ (h.length:ℝ)^2 * (2 * L / n) := by
        rw [← mul_div_assoc,le_div_iff₀ k]
        exact (mul_le_mul_of_nonneg_left q (Nat.cast_nonneg h.length)).trans_eq (by ring)
      linarith [div_nonneg z a.le,Nat.cast_nonneg (α := ℝ) (crowded L (starts h)).card]
    linarith [show 0 ≤ (h.length : ℝ) * C / Real.log n by positivity]
  refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
  rw [sub_le_iff_le_add,div_le_iff₀ a,add_mul,div_mul_cancel₀ _ a.ne']
  linarith

theorem expected_gap (n L m : ℕ) (hn : 2 ≤ n) (hp : 0 < L) (hl : L ≤ n)
    (pi : Fin L → ℝ) (p : ∀ i, 0 < pi i) (hpi : exposure pi = 1)
    (C : ℝ) (hc : 0 ≤ C) (c : ∀ i, -Real.log (pi i) ≤ C)
    (mu : ℝ) (w d : (Fin m → Fin n) → (Fin m → Fin L) → ℝ)
    (wn : ∀ x y, 0 ≤ w x y) (ws : ∀ x, ∑ y, w x y = 1)
    (hd : ∀ x y, ∃ X, isOrder X ∧ orbitBest pi X (applyHistory X (marks x y)) (d x y)) :
    0 ≤ errorByCount n L m mu w d ∧
    errorByCount n L m mu w d ≤
      |(m:ℝ)-mu| + m*C/Real.log n + ((m:ℝ)^2 + (m:ℝ)*((m:ℝ)-1)) * (2 * L / n) := by
  have k : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0<n)
  let B := |(m:ℝ)-mu| + m*C/Real.log n + (m:ℝ)^2 * (2 * L / n)
  have all (x : Fin m → Fin n) (y : Fin m → Fin L) :
      |d x y / Real.log n - mu| ≤ B + (crowded L x).card := by
    obtain ⟨X,v,b⟩ := hd x y
    have q := orbit_gap n L hn hp hl pi p hpi C hc c X v _ _ b
    have e : (marks x y).length = m := by simp [marks]
    have r : (crowded L (starts (marks x y))).card = (crowded L x).card :=
      crowd_cast e _ _ (by
        intro i
        unfold marks at i e
        unfold starts marks
        rw [List.get_eq_getElem,List.getElem_ofFn]
        rfl)
    rw [r,e] at q
    refine (abs_sub_le _ (m:ℝ) _).trans ?_
    unfold B
    linarith
  have row (x : Fin m → Fin n) :
      (∑ y, w x y * |d x y / Real.log n - mu|) ≤ B + (crowded L x).card := by
    refine (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (all x y) (wn x y)).trans_eq ?_
    rw [← sum_mul,ws,one_mul]
  unfold errorByCount
  refine ⟨div_nonneg (sum_nonneg fun x _ => sum_nonneg fun y _ =>
    mul_nonneg (wn x y) (abs_nonneg _)) (by positivity),?_⟩
  refine (div_le_div_of_nonneg_right (sum_le_sum fun x _ => row x) (by positivity)).trans ?_
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow,add_div,mul_comm _ B,mul_div_cancel_right₀ _ (by positivity)]
  have z := conditional_crowds n L m (by omega)
  unfold crowdMean at z
  unfold B
  linarith

end InversionMoments
