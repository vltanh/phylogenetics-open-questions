module

public import BlockGibbs.Core

@[expose] public section

noncomputable section

open scoped BigOperators
open Classical

namespace BlockGibbs

variable {α : Type} [Fintype α]

private theorem background_pos (M : Substitution α) (a : α) : 0 < background M a := by
  unfold background
  exact Finset.sum_pos' (fun z _ => (M.positive a z).le)
    ⟨a, Finset.mem_univ a, M.positive a a⟩

private theorem conditional_normalized (M : Substitution α) (a : α) :
    ∑ b, conditional M a b = 1 := by
  simp only [conditional, ← Finset.sum_div]
  exact div_self (background_pos M a).ne'

private theorem one_anchor_normalized (M : Substitution α) (d : ℕ) (anchor : Fin d) :
    (∑ z : Fin d → α, background M (z anchor) *
      ∏ b : Fin d, if anchor = b then 1 else conditional M (z anchor) (z b)) = 1 := by
  let factor (a : α) (j : Fin d) (b : α) :=
    if anchor = j then (if b = a then background M a else 0) else conditional M a b
  have hproduct (z : Fin d → α) (a : α) :
    (∏ j, factor a j (z j)) =
      if z anchor = a then background M a *
        ∏ j : Fin d, if anchor = j then 1 else conditional M a (z j) else 0 := by
    by_cases ha : z anchor = a
    · rw [if_pos ha]
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ anchor)]
      rw [← Finset.prod_erase_mul _ (fun j : Fin d =>
        if anchor = j then (1 : ℝ) else conditional M a (z j)) (Finset.mem_univ anchor)]
      simp only [factor, ha, ite_true, mul_one]
      rw [mul_comm]
      congr 1
      apply Finset.prod_congr rfl
      intro j hj
      have hne : anchor ≠ j := ((Finset.mem_erase.mp hj).1).symm
      simp [hne]
    · rw [if_neg ha]
      apply Finset.prod_eq_zero (Finset.mem_univ anchor)
      simp [factor, ha]
  have hs (z : Fin d → α) :
      (∑ a, ∏ j, factor a j (z j)) = background M (z anchor) *
      ∏ j : Fin d, if anchor = j then 1 else conditional M (z anchor) (z j) := by
    simp_rw [hproduct]
    simp
  calc
    _ = ∑ z : Fin d → α, ∑ a, ∏ j, factor a j (z j) := by simp_rw [hs]
    _ = ∑ a, ∑ z : Fin d → α, ∏ j, factor a j (z j) := Finset.sum_comm
    _ = ∑ a, ∏ j : Fin d, ∑ b, factor a j b := by simp_rw [← Fintype.prod_sum]
    _ = ∑ a, background M a := by
      apply Finset.sum_congr rfl
      intro a _
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ anchor)]
      have ho : (∏ j ∈ (Finset.univ : Finset (Fin d)).erase anchor, ∑ b, factor a j b) = 1 := by
        apply Finset.prod_eq_one
        intro j hj
        have hne : anchor ≠ j := ((Finset.mem_erase.mp hj).1).symm
        simp [factor, hne, conditional_normalized]
      rw [ho, one_mul]
      simp [factor]
    _ = _ := M.normalized

private theorem emission_ofFn (M : Substitution α) (d : ℕ) (z : Fin d → α) :
    emission M (List.ofFn z) =
      (∑ a : Fin d, background M (z a) *
        ∏ b : Fin d, if a = b then 1 else conditional M (z a) (z b)) / (d : ℝ) := by
  let e : Fin (List.ofFn z).length ≃ Fin d :=
    { toFun := Fin.cast List.length_ofFn
      invFun := Fin.cast List.length_ofFn.symm
      left_inv := fun _ => Fin.ext rfl
      right_inv := fun _ => Fin.ext rfl }
  unfold emission
  rw [show ((List.ofFn z).length : ℝ) = d by exact_mod_cast List.length_ofFn]
  congr 1
  apply Fintype.sum_equiv e
  intro a
  simp only [List.get_ofFn]
  change background M (z (e a)) * _ = background M (z (e a)) * _
  congr 1
  apply Fintype.prod_equiv e
  intro b
  change (if a = b then 1 else conditional M (z (e a)) (z (e b))) =
    if e a = e b then 1 else conditional M (z (e a)) (z (e b))
  simp only [e.apply_eq_iff_eq]

theorem column_normalized (M : Substitution α) (d : ℕ) (hd : 0 < d) :
    ∑ z : (Fin d → α), emission M (List.ofFn z) = 1 := by
  simp_rw [emission_ofFn]
  rw [← Finset.sum_div, Finset.sum_comm]
  simp_rw [one_anchor_normalized]
  simp [Nat.ne_of_gt hd]

theorem singleton_emission (M : Substitution α) (a : α) :
    emission M [a] = background M a := by
  simp [emission, Fin.sum_univ_one, Fin.prod_univ_one]

theorem pair_emission (M : Substitution α) (a b : α) :
    emission M [a, b] = M.joint a b := by
  simp [emission, Fin.sum_univ_two, Fin.prod_univ_two, conditional]
  field_simp [(background_pos M a).ne', (background_pos M b).ne']
  rw [M.symmetric b a]
  ring

private def odds (M : Substitution α) (z : List α) : ℝ :=
  match z with
  | [x, y] => M.joint x y / (background M x * background M y)
  | _ => 1

private def residual (c : Support 2) (obs : Fin 2 → List α) : Fin 2 → List α :=
  fun h => if h ∈ c then (obs h).tail else obs h

private def columnLabels (c : Support 2) (obs : Fin 2 → List α) : List α :=
  (List.finRange 2).filterMap (fun h => if h ∈ c then (obs h).head? else none)

private def firstBackground (M : Substitution α) (c : Support 2)
    (obs : Fin 2 → List α) (h : Fin 2) : ℝ :=
  if h ∈ c then ((obs h).head?.map (background M)).getD 1 else 1

private theorem labels_formula (c : Support 2) (obs : Fin 2 → List α) :
    columnLabels c obs =
      (if 0 ∈ c then (obs 0).head?.toList else []) ++
      (if 1 ∈ c then (obs 1).head?.toList else []) := by
  unfold columnLabels
  have hs : List.finRange 2 = [0,1] := by decide
  rw [hs]
  by_cases h0 : (0 : Fin 2) ∈ c <;> by_cases h1 : (1 : Fin 2) ∈ c <;>
    cases e0 : (obs 0).head? <;> cases e1 : (obs 1).head? <;>
    simp [List.filterMap_cons, h0, h1, e0, e1]

private theorem column_factor (M : Substitution α) (c : Support 2)
    (obs : Fin 2 → List α) (hn : c.Nonempty)
    (supplies : ∀ h ∈ c, obs h ≠ []) :
    emission M (columnLabels c obs) =
      (∏ h, firstBackground M c obs h) * odds M (columnLabels c obs) := by
  rw [labels_formula, Fin.prod_univ_two]
  by_cases h0 : (0 : Fin 2) ∈ c <;> by_cases h1 : (1 : Fin 2) ∈ c
  · cases ha : obs 0 with
    | nil => exact (supplies 0 h0 ha).elim
    | cons a rest =>
      cases hb : obs 1 with
      | nil => exact (supplies 1 h1 hb).elim
      | cons b tail =>
        simp [h0, h1, ha, hb, firstBackground, pair_emission, odds]
        field_simp [(background_pos M a).ne', (background_pos M b).ne']
  · cases ha : obs 0 with
    | nil => exact (supplies 0 h0 ha).elim
    | cons a rest => simp [h0, h1, ha, firstBackground, singleton_emission, odds]
  · cases hb : obs 1 with
    | nil => exact (supplies 1 h1 hb).elim
    | cons b tail => simp [h0, h1, hb, firstBackground, singleton_emission, odds]
  · obtain ⟨h, hh⟩ := hn
    fin_cases h
    · exact (h0 hh).elim
    · exact (h1 hh).elim

private theorem likelihood_factor (M : Substitution α) (obs : Fin 2 → List α)
    (a : Alignment 2) (active : ∀ c ∈ a, c.Nonempty)
    (lengths : ∀ h, rowLength a h = (obs h).length) :
    likelihood M obs a = sourceLikelihood M obs a := by
  induction a generalizing obs with
  | nil =>
    have empty (h : Fin 2) : obs h = [] := List.length_eq_zero_iff.mp (lengths h).symm
    simp [likelihood, sourceLikelihood, columns, empty]
  | cons c rest ih =>
    have hactive : ∀ d ∈ rest, d.Nonempty := fun d hd => active d (List.mem_cons_of_mem _ hd)
    have hlength (h : Fin 2) : rowLength (c::rest) h = rowLength rest h + if h ∈ c then 1 else 0 := by
      by_cases hm : h ∈ c <;> simp [rowLength, hm]
    have hs (h : Fin 2) (hm : h ∈ c) : obs h ≠ [] := by
      intro he
      have hl := lengths h
      rw [hlength, if_pos hm, he] at hl
      simp at hl
    have nextlen (h : Fin 2) : rowLength rest h = (residual c obs h).length := by
      have hl := lengths h
      rw [hlength] at hl
      by_cases hm : h ∈ c
      · simp [residual, hm] at hl ⊢
        omega
      · simpa [residual, hm] using hl
    have hr := ih (residual c obs) hactive nextlen
    have splitBackground (h : Fin 2) : ((obs h).map (background M)).prod =
        firstBackground M c obs h * (((residual c obs h).map (background M)).prod) := by
      by_cases hm : h ∈ c
      · cases hh : obs h with
        | nil => exact (hs h hm hh).elim
        | cons head tail => simp [firstBackground, residual, hm, hh]
      · simp [firstBackground, residual, hm]
    have prodBackground : (∏ h : Fin 2, ((obs h).map (background M)).prod) =
        (∏ h : Fin 2, firstBackground M c obs h) *
          (∏ h : Fin 2, ((residual c obs h).map (background M)).prod) := by
      simp_rw [splitBackground, Finset.prod_mul_distrib]
    change emission M (columnLabels c obs) * likelihood M (residual c obs) rest =
      (∏ h : Fin 2, ((obs h).map (background M)).prod) *
        (odds M (columnLabels c obs) * ((columns rest (residual c obs)).map (odds M)).prod)
    rw [column_factor M c obs (active c (List.mem_cons_self ..)) hs, hr, prodBackground]
    change _ * ((∏ h : Fin 2, ((residual c obs h).map (background M)).prod) *
        ((columns rest (residual c obs)).map (odds M)).prod) = _
    ring

theorem source_pair_specialization
    (M : Substitution α) (q : ℝ) (p : ℕ → ℝ) (count : ℕ → ℕ)
    (obs : Fin 2 → List α) (a : Alignment 2)
    (ha : legal (fun h => (obs h).length) a) :
    q * (p (blockCount a) / (count (blockCount a) : ℝ)) * likelihood M obs a =
      q * (p (blockCount a) / (count (blockCount a) : ℝ)) * sourceLikelihood M obs a := by
  rw [likelihood_factor M obs a ha.1 ha.2.1]

end BlockGibbs
