module
public import BOne.Population

public noncomputable section
open scoped BigOperators
namespace BOne

theorem leaves_le_pow_height (t : Tree) : leaves t ≤ 2 ^ height t := by
  induction t with
  | leaf => decide
  | fork a b ha hb =>
    rw [leaves, height, pow_succ, Nat.mul_two]
    have ha' : 2 ^ height a ≤ 2 ^ max (height a) (height b) :=
      Nat.pow_le_pow_right (by decide) (le_max_left _ _)
    have hb' : 2 ^ height b ≤ 2 ^ max (height a) (height b) :=
      Nat.pow_le_pow_right (by decide) (le_max_right _ _)
    omega

private theorem sum_map_bound {α : Type} (l : List α) (f g : α → ℚ)
    (h : ∀ t ∈ l, f t ≤ g t) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (by simp)) (ih fun t ht => h t (by simp [ht]))

theorem toll_nonneg (t : Tree) : 0 ≤ toll t := by
  unfold toll
  positivity

theorem tau_nonneg (M : Model) (n : ℕ) : 0 ≤ tau M n := by
  unfold tau avg mass
  apply div_nonneg <;> apply List.sum_nonneg
  · intro x hx
    rcases List.mem_map.mp hx with ⟨t, _, rfl⟩
    exact mul_nonneg (by positivity) (toll_nonneg t)
  · intro x hx
    rcases List.mem_map.mp hx with ⟨t, _, rfl⟩
    positivity

theorem tau_le_inv_clog (M : Model) (n : ℕ) (hn : 2 ≤ n) :
    tau M n ≤ (Nat.clog 2 n : ℚ)⁻¹ := by
  change weightedSum M n toll / mass M n ≤ _
  rw [div_le_iff₀ (mass_pos M n (by omega)), mul_comm _ (mass M n)]
  unfold weightedSum mass
  rw [← List.sum_map_mul_right]
  refine sum_map_bound _ _ _ fun t ht => ?_
  have hleaves : leaves t = n :=
    (leaves_of_tree ht).trans (by omega)
  have hclog : Nat.clog 2 n ≤ height t :=
    Nat.clog_le_of_le_pow (hleaves ▸ leaves_le_pow_height t)
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (by exact_mod_cast Nat.clog_pos (by decide) hn)
    (by exact_mod_cast hclog)) (by positivity)

theorem tau_le_one (M : Model) (n : ℕ) (hn : 2 ≤ n) : tau M n ≤ 1 := by
  apply (tau_le_inv_clog M n hn).trans
  exact (inv_le_one₀ (by exact_mod_cast Nat.clog_pos (by decide) hn)).mpr
    (by exact_mod_cast Nat.clog_pos (by decide) hn)

end BOne
