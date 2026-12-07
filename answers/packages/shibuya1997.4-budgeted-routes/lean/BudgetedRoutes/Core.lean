module

public import BudgetedRoutes.Defs

public section

open scoped BigOperators

namespace BudgetedRoutes

noncomputable section

attribute [local instance] Classical.propDecidable

theorem budget_walk_eq {V : Type} (source target : V) (B : ℕ) (p : List (Road V)) :
    budgetWalk target source B p ↔ routeFrom target source p ∧ resource p ≤ B := by
  induction p generalizing source B with
  | nil => simp [budgetWalk, routeFrom, resource]
  | cons e rest ih =>
    rw [budgetWalk, routeFrom, ih]
    simp only [resource, List.map_cons, List.sum_cons]
    change (_ ∧ _ ∧ e.resource ≤ B ∧ _ ∧ resource rest ≤ B - e.resource) ↔
      ((_ ∧ _ ∧ _) ∧ e.resource + resource rest ≤ B)
    constructor
    · rintro ⟨hv, he, hb, htail, htotal⟩
      exact ⟨⟨hv, he, htail⟩, by omega⟩
    · rintro ⟨⟨hv, he, htail⟩, htotal⟩
      exact ⟨hv, he, by omega, htail, by omega⟩

theorem length_le_budget {V : Type} (source target : V) (B : ℕ) (p : List (Road V))
    (hp : budgetWalk target source B p) :
    p.length ≤ B := by
  have hbound : p.length ≤ resource p := by
    clear hp
    induction p with
    | nil => simp [resource]
    | cons e rest ih =>
      change rest.length + 1 ≤ e.resource + resource rest
      have hpos := e.positive
      omega
  exact hbound.trans ((budget_walk_eq source target B p).mp hp).2

theorem lagrangian_consistent {V : Type} (t : ℚ) (e : Road V) (q : ℕ) (he : e.resource ≤ q)
    (D : ℚ → V → ℚ) (M : Finset ℚ) (hn : M.Nonempty)
    (bellman : ∀ μ ∈ M, D μ e.tail ≤ e.cost t + μ * e.resource + D μ e.head) :
    heuristic D M hn e.tail q ≤ e.cost t + heuristic D M hn e.head (q - e.resource) := by
  unfold heuristic
  apply Finset.sup'_le
  intro μ hμ
  have hstep := bellman μ hμ
  let lower (ν : ℚ) : ℚ := D ν e.head - ν * ((q - e.resource : ℕ) : ℚ)
  have hupper : lower μ ≤ M.sup' hn lower := Finset.le_sup' lower hμ
  have hcost : D μ e.tail - μ * (q : ℚ) ≤ e.cost t + lower μ := by
    unfold lower
    rw [Nat.cast_sub he, mul_sub]
    linarith
  exact hcost.trans (add_le_add (le_refl (e.cost t)) hupper)

theorem lagrangian_admissible {V : Type} (t : ℚ) (v target : V) (q : ℕ)
    (p : List (Road V)) (hp : budgetWalk target v q p)
    (D : ℚ → V → ℚ) (M : Finset ℚ) (hn : M.Nonempty)
    (nonnegative : ∀ μ ∈ M, 0 ≤ μ)
    (relaxedBound : ∀ μ ∈ M, D μ v ≤ pathCost p t + μ * resource p) :
    heuristic D M hn v q ≤ pathCost p t := by
  unfold heuristic
  apply Finset.sup'_le
  intro μ hμ
  have hres : (resource p : ℚ) ≤ q := by
    exact_mod_cast ((budget_walk_eq v target q p).mp hp).2
  have hscaled := mul_le_mul_of_nonneg_left hres (nonnegative μ hμ)
  have hrelax := relaxedBound μ hμ
  linarith

theorem qualifying_suffix_passes_bound {V : Type} (t best cap ε : ℚ)
    (before after : List (Road V)) (hcap : best ≤ cap)
    (hnear : pathCost (before ++ after) t ≤ best + ε) (estimate : ℚ)
    (hlower : estimate ≤ pathCost after t) :
    pathCost before t + estimate ≤ cap + ε := by
  have happend : pathCost (before ++ after) t = pathCost before t + pathCost after t := by
    simp [pathCost, List.sum_append]
  rw [happend] at hnear
  linarith

theorem reduced_cost_telescopes {V : Type} (source target : V) (B : ℕ)
    (p : List (Road V)) (hp : budgetWalk target source B p) (t : ℚ) (D : V → ℕ → ℚ)
    (hgoal : ∀ r, D target r = 0) :
    totalReducedCost t D B p = pathCost p t - D source B := by
  induction p generalizing source B with
  | nil =>
    have hv : source = target := hp
    simp [hv, hgoal, totalReducedCost, pathCost]
  | cons e rest ih =>
    obtain ⟨_, rfl, _, hrest⟩ := hp
    rw [totalReducedCost, ih e.head (B - e.resource) hrest]
    simp only [pathCost, List.map_cons, List.sum_cons]
    ring

theorem some_near_iff_checkpoint {I : Type} [Fintype I] [Nonempty I]
    (a b : I → ℚ) (lo hi ε : ℚ) (i : I) (C : Checkpoints (optimum a b) lo hi) :
    (∃ t, lo ≤ t ∧ t ≤ hi ∧ line (a i) (b i) t ≤ optimum a b t + ε) ↔
    ∃ t ∈ C.points, line (a i) (b i) t ≤ optimum a b t + ε := by
  constructor
  · rintro ⟨t, htlo, hthi, hnear⟩
    obtain ⟨l, hl, r, hr, hlt, htr, a', b', hline⟩ := C.cover t htlo hthi
    rw [hline t hlt htr] at hnear
    by_cases hs : b' ≤ b i
    · refine ⟨l, hl, ?_⟩
      rw [hline l le_rfl (hlt.trans htr)]
      have hm := mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hlt)
      unfold line at *
      nlinarith
    · refine ⟨r, hr, ?_⟩
      rw [hline r (hlt.trans htr) le_rfl]
      have hm := mul_nonneg (sub_nonneg.mpr (le_of_not_ge hs)) (sub_nonneg.mpr htr)
      unfold line at *
      nlinarith
  · rintro ⟨t, ht, hn⟩
    exact ⟨t, (C.inside t ht).1, (C.inside t ht).2, hn⟩

theorem qualifying_is_closed_interval {I : Type} [Fintype I] [Nonempty I]
    (a b : I → ℚ) (lo hi ε : ℚ) (i : I)
    (has : ∃ t, lo ≤ t ∧ t ≤ hi ∧ line (a i) (b i) t ≤ optimum a b t + ε) :
    ∃ l r : ℚ, lo ≤ l ∧ l ≤ r ∧ r ≤ hi ∧
      ∀ t : ℚ, (lo ≤ t ∧ t ≤ hi ∧ line (a i) (b i) t ≤ optimum a b t + ε) ↔ l ≤ t ∧ t ≤ r := by
  have compare (t : ℚ) : line (a i) (b i) t ≤ optimum a b t + ε ↔
      ∀ j, (b i - b j) * t ≤ a j + ε - a i := by
    constructor
    · intro ht j
      have hmin : optimum a b t ≤ line (a j) (b j) t :=
        Finset.inf'_le _ (Finset.mem_univ j)
      unfold line at *
      linarith
    · intro ht
      have hlow : line (a i) (b i) t - ε ≤ optimum a b t := by
        apply Finset.le_inf'
        intro j _
        have hb := ht j
        unfold line at *
        linarith
      linarith
  let low (j : I) := if b i - b j < 0 then (a j + ε - a i) / (b i - b j) else lo
  let high (j : I) := if 0 < b i - b j then (a j + ε - a i) / (b i - b j) else hi
  let l := max lo (Finset.univ.sup' Finset.univ_nonempty low)
  let r := min hi (Finset.univ.inf' Finset.univ_nonempty high)
  obtain ⟨t₀, h₀l, h₀r, h₀⟩ := has
  have h₀ineq := (compare t₀).mp h₀
  have bounds (t : ℚ) :
      (lo ≤ t ∧ t ≤ hi ∧ line (a i) (b i) t ≤ optimum a b t + ε) ↔ l ≤ t ∧ t ≤ r := by
    simp only [l, r, max_le_iff, le_min_iff, Finset.sup'_le_iff, Finset.le_inf'_iff,
      Finset.mem_univ, true_implies, compare]
    constructor
    · rintro ⟨hlo, hhi, h⟩
      refine ⟨⟨hlo, fun j => ?_⟩, ⟨hhi, fun j => ?_⟩⟩
      · unfold low
        split_ifs with hneg
        · apply (div_le_iff_of_neg hneg).mpr
          simpa [mul_comm] using h j
        · exact hlo
      · unfold high
        split_ifs with hpos
        · apply (le_div_iff₀ hpos).mpr
          simpa [mul_comm] using h j
        · exact hhi
    · rintro ⟨⟨hlo, hl⟩, ⟨hhi, hr⟩⟩
      refine ⟨hlo, hhi, fun j => ?_⟩
      rcases lt_trichotomy (b i - b j) 0 with hneg | hz | hpos
      · have hle := (div_le_iff_of_neg hneg).mp (by simpa only [low, ite_eq_left hneg] using hl j)
        simpa [mul_comm] using hle
      · simpa [hz] using h₀ineq j
      · have hle := (le_div_iff₀ hpos).mp (by simpa only [high, ite_eq_left hpos] using hr j)
        simpa [mul_comm] using hle
  have hmid := (bounds t₀).mp ⟨h₀l, h₀r, h₀⟩
  exact ⟨l, r, le_max_left _ _, hmid.1.trans hmid.2, min_le_left _ _, bounds⟩

theorem tariff_example (t : ℚ) (_ht : 0 ≤ t ∧ t ≤ 4) :
    optimum exampleTime exampleToll t = min (2 + 4 * t) 10 ∧
    (6 + 2 * t = optimum exampleTime exampleToll t ↔ t = 2) ∧
    (7 + 2 * t ≤ optimum exampleTime exampleToll t + 2 ↔ 3 / 2 ≤ t ∧ t ≤ 5 / 2) := by
  have hopt : optimum exampleTime exampleToll t = min (2 + 4 * t) 10 := by
    apply le_antisymm
    · apply le_min
      · have ha : optimum exampleTime exampleToll t ≤ line (exampleTime 0) (exampleToll 0) t :=
          Finset.inf'_le _ (Finset.mem_univ (0 : Fin 4))
        simpa [line, exampleTime, exampleToll] using ha
      · have ha : optimum exampleTime exampleToll t ≤ line (exampleTime 1) (exampleToll 1) t :=
          Finset.inf'_le _ (Finset.mem_univ (1 : Fin 4))
        simpa [line, exampleTime, exampleToll] using ha
    · apply Finset.le_inf'
      intro i _
      fin_cases i <;> norm_num [line, exampleTime, exampleToll]
      all_goals
        rcases le_total t 2 with h | h
        · left
          linarith
        · right
          linarith
  rw [hopt]
  refine ⟨rfl, ?_, ?_⟩
  · rcases le_total t 2 with h | h
    · rw [min_eq_left (by linarith)]
      constructor <;> intro hEq <;> linarith
    · rw [min_eq_right (by linarith)]
      constructor <;> intro hEq <;> linarith
  · rcases le_total t 2 with h | h
    · rw [min_eq_left (by linarith)]
      constructor
      · intro hNear
        constructor <;> linarith
      · rintro ⟨h₁, h₂⟩
        linarith
    · rw [min_eq_right (by linarith)]
      constructor
      · intro hNear
        constructor <;> linarith
      · rintro ⟨h₁, h₂⟩
        linarith

end

end BudgetedRoutes
