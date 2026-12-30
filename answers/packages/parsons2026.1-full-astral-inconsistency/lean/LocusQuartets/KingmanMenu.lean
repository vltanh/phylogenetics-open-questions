module

public import LocusQuartets.KingmanWeighted

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Kingman

open Root

/-- All split scores in a report are evaluated on a common genealogy. -/
def testScores (m : ℕ) (g : Split → Tree → ℕ) (a b : Split) (f : ℝ → ℝ) : ℝ :=
  ((histories (size m - 1) m).map fun t =>
    (t.1 : ℝ) * f ((g a t.2 : ℝ) - g b t.2)).sum / count m

theorem testScores_pairEval {m : ℕ} (hm : 0 < m) (g : Split → Tree → ℕ)
    (a b : Split) (f : ℝ → ℝ) :
    testScores m g a b f =
      pairEval (fun t => f ((g a t : ℝ) - g b t)) (size m) (initial m) := by
  rw [pairEval_initial _ _ hm]
  rfl

def BoundedReport (m n : ℕ) (g : Split → Tree → ℕ) : Prop :=
  ∀ t : Tree, t.On m → ∀ s, g s t ≤ (n+1)^4

variable {m n : ℕ} {g : Split → Tree → ℕ}

/-- The fallback is only used outside the support of the genealogy law. -/
def report (h : BoundedReport m n g) (t : Tree) : Report n := by
  classical
  exact if ht : t.On m then
    ⟨⟨_, Nat.lt_succ_of_le (h t ht .xy)⟩, ⟨_, Nat.lt_succ_of_le (h t ht .xz)⟩,
      ⟨_, Nat.lt_succ_of_le (h t ht .xw)⟩⟩
    else ⟨0,0,0⟩

def pushMass (m : ℕ) (v : Tree → Report n) (r : Report n) : ℝ :=
  ((histories (size m - 1) m).map fun t =>
    if v t.2 = r then (t.1 : ℝ) else 0).sum / count m

private theorem push_integral (m : ℕ) (v : Tree → Report n) (u : Report n → ℝ) :
    (∑ r, pushMass m v r * u r) =
      ((histories (size m - 1) m).map fun t => (t.1 : ℝ) * u (v t.2)).sum / count m := by
  simp only [pushMass, div_mul_eq_mul_div, ← Finset.sum_div]
  congr 1
  generalize histories (size m - 1) m = l
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ih]
    simp [ite_mul]

def pushMenu {m : ℕ} (hm : 0 < m) (v : Tree → Report n) : Menu n where
  mass := pushMass m v
  nonneg := by
    intro r
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply List.sum_nonneg
    intro x hx
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hx
    split <;> positivity
  total := by
    have h := push_integral m v (fun _ => 1)
    have hp := right_ne_zero_of_mul_eq_one (rankMass_count m hm)
    have he : (count m : ℝ) = ((histories (size m - 1) m).map fun t => (t.1 : ℝ)).sum := by
      simp [count,List.map_map,Function.comp_def]
    simp only [mul_one, ← he, div_self hp] at h
    exact h

def reportMenu (hm : 0 < m) (h : BoundedReport m n g) := pushMenu hm (report h)

theorem report_integral (hm : 0 < m) (h : BoundedReport m n g)
    (u : Report n → ℝ) (v : Tree → ℝ) (he : ∀ t : Tree, t.On m → u (report h t) = v t) :
    (∑ r, (reportMenu hm h).mass r * u r) =
      ((histories (size m - 1) m).map fun t => (t.1 : ℝ) * v t.2).sum / count m := by
  rw [reportMenu, pushMenu]
  simp only
  rw [push_integral]
  congr 2
  apply List.map_congr_left
  intro t ht
  rw [he _ (shape_on (List.mem_map_of_mem (f := Prod.snd) ht))]

theorem reportMenu_run (hm : 0 < m) (h : BoundedReport m n g) (f : ℝ → ℝ) :
    (reportMenu hm h).run f = testScores m g .xy .xz f := by
  refine report_integral hm h (fun r => f r.diff)
    (fun t => f ((g .xy t : ℝ) - g .xz t)) ?_
  intro t ht
  simp [Report.diff,report,ht]

theorem reportMenu_cycle (hm : 0 < m) (h : BoundedReport m n g) (f : ℝ → ℝ) :
    (reportMenu hm h).cycle f =
      (testScores m g .xy .xz f + testScores m g .xz .xw f + testScores m g .xw .xy f) / 3 := by
  have hx := report_integral hm h (fun r => f ((r.xy.val : ℝ) - r.xz.val))
    (fun t => f ((g .xy t : ℝ) - g .xz t)) (fun t ht => by simp [report,ht])
  have hy := report_integral hm h (fun r => f ((r.xz.val : ℝ) - r.xw.val))
    (fun t => f ((g .xz t : ℝ) - g .xw t)) (fun t ht => by simp [report,ht])
  have hz := report_integral hm h (fun r => f ((r.xw.val : ℝ) - r.xy.val))
    (fun t => f ((g .xw t : ℝ) - g .xy t)) (fun t ht => by simp [report,ht])
  simp only [Menu.cycle, mul_add, ← Finset.sum_div, Finset.sum_add_distrib, hx,hy,hz,testScores]

/-- A bounded score law invariant under cycling can be sampled from one
menu, with or without the random rotation. -/
theorem cyclic_menu (hm : 0 < m) (h : BoundedReport m n g)
    (hc : ∀ f, testScores m g .xy .xz f =
      (testScores m g .xy .xz f + testScores m g .xz .xw f + testScores m g .xw .xy f) / 3) :
    ∃ d : Menu n, ∀ f, d.run f = testScores m g .xy .xz f ∧
      d.cycle f = testScores m g .xy .xz f := by
  exact ⟨reportMenu hm h, fun f => ⟨reportMenu_run _ _ _, (reportMenu_cycle _ _ _).trans (hc f).symm⟩⟩

end LocusQuartets.Kingman
