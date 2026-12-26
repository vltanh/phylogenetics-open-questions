module

public import ComponentSampling.Defs

public section

open scoped BigOperators

namespace ComponentSampling

private theorem prod_indicators {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (∏ x ∈ s, if p x then (1 : ℤ) else 0) = if ∀ x ∈ s, p x then 1 else 0 := by
  classical
  by_cases h : ∀ x ∈ s, p x
  · rw [ite_eq_left h]
    exact Finset.prod_eq_one (fun x hx => ite_eq_left (h x hx))
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨x, hx, hp⟩ := h
    exact Finset.prod_eq_zero hx (ite_eq_right hp)

private theorem sum_indicators {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (∑ x ∈ s, if p x then (1 : ℤ) else 0) = ((s.filter p).card : ℤ) := by
  rw [← Finset.sum_filter p, Finset.card_eq_sum_ones, Nat.cast_sum]
  simp

theorem forbidden_cherry_count {Tree Mark : Type*} [DecidableEq Mark]
    (trees : Finset Tree) (marks : Finset Mark) (b : ℕ) (hasCherry : Mark → Tree → Bool)
    (hCount : ∀ q ∈ marks.powerset,
      (trees.filter (fun t => ∀ m ∈ q, hasCherry m t = true)).card =
        treeCount (b - q.card)) :
    ((trees.filter (fun t => ∀ m ∈ marks, hasCherry m t = false)).card : ℤ) =
      cherryCount b marks.card := by
  classical
  let ind (m : Mark) (t : Tree) : ℤ := if hasCherry m t = true then 1 else 0
  have compl (m : Mark) (t : Tree) :
      1 - ind m t = if hasCherry m t = false then 1 else 0 := by
    cases h : hasCherry m t <;> simp [ind, h]
  have expand (t : Tree) :
      (∏ m ∈ marks, (1 - ind m t)) =
        ∑ q ∈ marks.powerset, (-1 : ℤ) ^ q.card * ∏ m ∈ q, ind m t := by
    simpa only [Finset.prod_const_one, mul_one] using
      Finset.prod_sub (fun _ => (1 : ℤ)) (fun m => ind m t) marks
  calc
    _ = ∑ t ∈ trees, ∏ m ∈ marks, (1 - ind m t) := by
      simp_rw [compl, prod_indicators]
      exact (sum_indicators _ _).symm
    _ = ∑ q ∈ marks.powerset, (-1 : ℤ) ^ q.card * (treeCount (b - q.card) : ℤ) := by
      simp_rw [expand]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun q hq => ?_)
      rw [← Finset.mul_sum]
      simp_rw [ind, prod_indicators, sum_indicators, hCount q hq]
    _ = _ := by
      rw [Finset.sum_powerset, cherryCount]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.sum_powersetCard j marks
        (fun k => (-1 : ℤ) ^ k * (treeCount (b - k) : ℤ))]
      rw [nsmul_eq_mul]
      ring

private def cherryTerm (b f j : ℕ) : ℤ :=
  (-1 : ℤ) ^ j * (f.choose j : ℤ) * (treeCount (b - j) : ℤ)

private theorem cherry_succ (b f : ℕ) :
    cherryCount (b + 1) (f + 1) = cherryCount (b + 1) f - cherryCount b f := by
  change (∑ j ∈ Finset.range (f + 1 + 1), cherryTerm (b + 1) (f + 1) j) =
    (∑ j ∈ Finset.range (f + 1), cherryTerm (b + 1) f j) -
      ∑ j ∈ Finset.range (f + 1), cherryTerm b f j
  have step (j : ℕ) : cherryTerm (b + 1) (f + 1) (j + 1) =
      cherryTerm (b + 1) f (j + 1) - cherryTerm b f j := by
    simp only [cherryTerm, Nat.choose_succ_succ, Nat.succ_sub_succ_eq_sub, Nat.cast_add, pow_succ]
    ring
  have zeroTerm : cherryTerm (b + 1) (f + 1) 0 = cherryTerm (b + 1) f 0 := by
    simp [cherryTerm]
  have extend : (∑ j ∈ Finset.range (f + 1), cherryTerm (b + 1) f (j + 1)) +
      cherryTerm (b + 1) f 0 = ∑ j ∈ Finset.range (f + 1), cherryTerm (b + 1) f j := by
    rw [← Finset.sum_range_succ', Finset.sum_range_succ]
    simp [cherryTerm]
  rw [Finset.sum_range_succ', zeroTerm]
  simp_rw [step, Finset.sum_sub_distrib]
  linarith

private theorem treeCount_succ (b : ℕ) (hb : 1 ≤ b) :
    (treeCount (b + 1) : ℤ) = (2 * (b : ℤ) - 1) * (treeCount b : ℤ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  simp only [treeCount, Nat.succ_ne_zero, ite_false, Nat.succ_sub_one]
  rw [Finset.prod_range_succ, Nat.cast_mul]
  push_cast
  ring

private theorem cherry_bounds (f b : ℕ) (hPairs : 2 * f ≤ b) :
    (treeCount b : ℤ) - (f : ℤ) * (treeCount (b - 1) : ℤ) ≤ cherryCount b f ∧
      0 ≤ cherryCount b f ∧
      cherryCount b f ≤ (treeCount b : ℤ) := by
  induction f generalizing b with
  | zero => simp [cherryCount]
  | succ f ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
    obtain ⟨lower, _, upper⟩ := ih (k + 1) (by omega)
    obtain ⟨_, nonneg, upperPrev⟩ := ih k (by omega)
    rw [cherry_succ]
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at lower ⊢
    have hfactor : (f : ℤ) + 1 ≤ 2 * (k : ℤ) - 1 := by omega
    have hn : 0 ≤ (treeCount k : ℤ) := by positivity
    have hprod := mul_le_mul_of_nonneg_right hfactor hn
    have hstep := treeCount_succ k (by omega)
    exact ⟨by linarith, by linarith, by linarith⟩

theorem two_thirds_acceptance (b f : ℕ) (hPairs : 2 * f ≤ b)
    (hFeasible : 0 < cherryCount b f) :
    2 * (treeCount b : ℤ) ≤ 3 * cherryCount b f := by
  by_cases small : b ≤ 4
  · have smallF : f ≤ 2 := by omega
    interval_cases b <;> interval_cases f <;>
      norm_num [cherryCount, treeCount, Finset.sum_range_succ, Finset.prod_range_succ] at *
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
    have hstep := treeCount_succ k (by omega)
    have hfactor : 3 * (f : ℤ) ≤ 2 * (k : ℤ) - 1 := by omega
    have hn : 0 ≤ (treeCount k : ℤ) := by positivity
    have hprod := mul_le_mul_of_nonneg_right hfactor hn
    have low := (cherry_bounds f (k + 1) hPairs).1
    simp only [Nat.add_sub_cancel] at low
    linarith

end ComponentSampling
