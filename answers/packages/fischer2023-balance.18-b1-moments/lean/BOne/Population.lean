module
public import BOne.MomentRecurrence

@[expose] public noncomputable section
open scoped BigOperators
open Finset Finset.HasAntidiagonal
namespace BOne

def weightedSum (M : Model) (n : ℕ) (f : Tree → ℚ) : ℚ :=
  ((trees (n-1)).map (fun t => (weight M t : ℚ) * f t)).sum

private theorem total_count (xs : List Moment) :
    (total xs).count = (xs.map Moment.count).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change x.count + (total xs).count = x.count + (xs.map Moment.count).sum
    rw [ih]

private theorem total_first (xs : List Moment) :
    (total xs).first = (xs.map Moment.first).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change x.first + (total xs).first = x.first + (xs.map Moment.first).sum
    rw [ih]

private theorem list_sum_fin (m : ℕ) (f : Fin m → ℚ) :
    ((List.finRange m).map f).sum = ∑ i : Fin m, f i := by
  rw [← List.sum_toFinset f (List.nodup_finRange m), List.toFinset_finRange]

private theorem mass_split (M : Model) (m : ℕ) :
    mass M (m+2) = ∑ p ∈ antidiagonal m,
      (mult M (m+2) (p.1+1) : ℚ) * mass M (p.1+1) * mass M (p.2+1) := by
  have hc := congrArg Moment.count (actual_fork M 1 m m)
  rw [(actual_all M 1 proper (m+2) (m+1) (by omega)).1, total_count] at hc
  simp only [List.map_map, Function.comp_def, scale, join] at hc
  rw [list_sum_fin] at hc
  rw [hc, Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  have hi := i.isLt
  rw [(actual_all M 1 full (i.val+1) m (by omega)).1,
    (actual_all M 1 full (m+2-(i.val+1)) m (by omega)).1]
  have he : m+2-(i.val+1) = m-i.val+1 := by omega
  rw [he]
  ring

theorem proper_sum_split (M : Model) (m : ℕ) :
    weightedSum M (m+2) proper = ∑ p ∈ antidiagonal m,
      (mult M (m+2) (p.1+1) : ℚ) *
        (weightedSum M (p.1+1) full * mass M (p.2+1) +
        mass M (p.1+1) * weightedSum M (p.2+1) full) := by
  have hf := congrArg Moment.first (actual_fork M 1 m m)
  rw [(actual_all M 1 proper (m+2) (m+1) (by omega)).2.1, total_first] at hf
  simp only [List.map_map, Function.comp_def, scale, join, one_mul] at hf
  rw [list_sum_fin] at hf
  unfold weightedSum
  rw [hf, Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  have hi := i.isLt
  obtain ⟨hc1, hf1, _⟩ := actual_all M 1 full (i.val+1) m (by omega)
  obtain ⟨hc2, hf2, _⟩ := actual_all M 1 full (m+2-(i.val+1)) m (by omega)
  rw [hc1, hc2, hf1, hf2]
  have he : m+2-(i.val+1) = m-i.val+1 := by omega
  simp [he]

theorem cat_eq (n : ℕ) : cat n = catalan n := by
  rw [catalan_eq_centralBinom_div]
  rfl

private theorem catalan_positive (n : ℕ) : 0 < catalan n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [catalan_succ]
    have h := single_le_sum (f := fun i : Fin (n+1) => catalan i * catalan (n-i))
      (fun i _ => Nat.zero_le _) (mem_univ (0 : Fin (n+1)))
    exact ih.trans_le (by simpa using h)

theorem mass_pda (m : ℕ) : mass .pda (m+1) = cat m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp [mass, trees, weight, cat]
    | succ m =>
      rw [mass_split, cat_eq, catalan_succ']
      push_cast
      apply sum_congr rfl
      intro x hx
      have h := mem_antidiagonal.mp hx
      rw [ih x.1 (by omega), ih x.2 (by omega), cat_eq, cat_eq]
      simp [mult]

theorem yule_split_mass (m k l : ℕ) (h : k+l=m) :
    (mult .yule (m+2) (k+1) : ℚ) * k.factorial * l.factorial = m.factorial := by
  subst m
  simp [mult]
  have he := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k l)
  rw [show k+l-k = l by omega] at he
  exact_mod_cast he

theorem mass_yule (m : ℕ) : mass .yule (m+1) = m.factorial := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp [mass, trees, weight]
    | succ m =>
      rw [mass_split]
      have he : ∀ p ∈ antidiagonal m,
          (mult .yule (m+2) (p.1+1) : ℚ) * mass .yule (p.1+1) * mass .yule (p.2+1) =
            (m.factorial : ℚ) := by
        intro p hp
        have h := mem_antidiagonal.mp hp
        rw [ih p.1 (by omega), ih p.2 (by omega)]
        exact yule_split_mass m p.1 p.2 h
      rw [sum_congr rfl he, sum_const, Nat.card_antidiagonal, nsmul_eq_mul, Nat.factorial_succ]
      push_cast
      rfl

theorem mass_pos (M : Model) (n : ℕ) (hn : 0 < n) : 0 < mass M n := by
  have e : n-1+1=n := by omega
  cases M
  · rw [← e, mass_yule]
    exact_mod_cast Nat.factorial_pos (n-1)
  · rw [← e, mass_pda, cat_eq]
    exact_mod_cast catalan_positive (n-1)

theorem sum_eq_mass_mul_avg (M : Model) (n : ℕ) (hn : 0 < n) (f : Tree → ℚ) :
    weightedSum M n f = mass M n * avg M n f := by
  unfold avg weightedSum
  symm
  exact mul_div_cancel₀ _ (ne_of_gt (mass_pos M n hn))

theorem full_sum (M : Model) (n : ℕ) :
    weightedSum M n full = weightedSum M n proper + weightedSum M n toll := by
  unfold weightedSum
  rw [← List.sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  unfold proper
  ring

theorem full_avg (M : Model) (n : ℕ) : avg M n full = mean M n + tau M n := by
  unfold mean tau avg
  change weightedSum M n full / _ = weightedSum M n proper / _ + weightedSum M n toll / _
  rw [full_sum, add_div]

theorem mean_one (M : Model) : mean M 1 = 0 := by
  cases M <;> simp [mean, avg, mass, trees, proper, toll, height, full, weight]

theorem tau_one (M : Model) : tau M 1 = 0 := by
  cases M <;> simp [tau, avg, mass, trees, toll, height, weight]

end BOne
