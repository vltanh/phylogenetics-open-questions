import CycleCF.Defs

noncomputable section
open scoped BigOperators
namespace CycleCF

theorem model_matches (n : ℕ) (g : ℝ) (z : ℕ → ℝ) : Matches n (modelData g z) g z := by
  constructor <;> intros <;> rfl

theorem path_adjacent (z : ℕ → ℝ) (i : ℕ) : path z i (i + 1) = z i := by
  simp [path]

theorem path_step_right (z : ℕ → ℝ) {i j : ℕ} (hij : i ≤ j) :
    path z i (j + 1) = path z i j * z j :=
  Finset.prod_Ico_succ_top hij z

theorem path_step_left (z : ℕ → ℝ) {i j : ℕ} (hij : i < j) :
    path z i j = z i * path z (i + 1) j :=
  Finset.prod_eq_prod_Ico_succ_bot hij z

theorem path_bounds {n : ℕ} {g : ℝ} {z : ℕ → ℝ} (h : Law n g z)
    {i j : ℕ} (hj : j ≤ n + 2) : 0 < path z i j ∧ path z i j ≤ 1 := by
  have hz (r : ℕ) (hr : r ∈ Finset.Ico i j) : 0 < z r ∧ z r ≤ 1 := by
    have hrj := (Finset.mem_Ico.mp hr).2
    exact h.2.2 r (by omega)
  exact ⟨Finset.prod_pos (fun r hr => (hz r hr).1),
    Finset.prod_le_one₀ (fun r hr => (hz r hr).1.le) (fun r hr => (hz r hr).2)⟩

theorem hybrid_sum (g : ℝ) (z : ℕ → ℝ) (i j k : ℕ) :
    hybridMap g z i j k 0 + hybridMap g z i j k 1 + hybridMap g z i j k 2 = 1 := by
  dsimp [hybridMap]
  ring

theorem hybrid_left (g : ℝ) (z : ℕ → ℝ) (i j k : ℕ) :
    hybridMap g z i j k 0 - hybridMap g z i j k 1 = g * (1 - path z i j) := by
  dsimp [hybridMap]
  ring

theorem hybrid_right (g : ℝ) (z : ℕ → ℝ) (i j k : ℕ) :
    hybridMap g z i j k 2 - hybridMap g z i j k 1 = (1 - g) * (1 - path z j k) := by
  dsimp [hybridMap]
  ring

theorem tree_sum (z : ℕ → ℝ) (j k : ℕ) :
    treeMap z j k 0 + treeMap z j k 1 + treeMap z j k 2 = 1 := by
  dsimp [treeMap]
  ring

theorem triple_ext (u v : Fin 3 → ℝ)
    (hs : u 0 + u 1 + u 2 = v 0 + v 1 + v 2)
    (hl : u 0 - u 1 = v 0 - v 1) (hr : u 2 - u 1 = v 2 - v 1) : u = v := by
  funext a
  fin_cases a <;> dsimp <;> linarith

theorem left_of_matches {n : ℕ} {D : Data} {g : ℝ} {z : ℕ → ℝ}
    (h : Matches n D g z) {i j : ℕ} (hij : i < j) (hj : j ≤ n + 1) :
    left n D i j = g * (1 - path z i j) := by
  unfold left
  rw [h.hybrid i j (n + 2) hij (by omega) (by omega)]
  exact hybrid_left g z i j (n + 2)

theorem right_of_matches {n : ℕ} {D : Data} {g : ℝ} {z : ℕ → ℝ}
    (h : Matches n D g z) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n + 2) :
    right D i j = (1 - g) * (1 - path z i j) := by
  unfold right
  rw [h.hybrid 0 i j (by omega) hij hj]
  exact hybrid_right g z 0 i j

theorem ell_of_matches {n : ℕ} {D : Data} {g : ℝ} {z : ℕ → ℝ}
    (h : Matches n D g z) {i : ℕ} (hi : i ≤ n) :
    ell n D i = g * (1 - z i) := by
  simpa [ell, path_adjacent] using left_of_matches h (Nat.lt_succ_self i) (by omega : i + 1 ≤ n + 1)

theorem rho_of_matches {n : ℕ} {D : Data} {g : ℝ} {z : ℕ → ℝ}
    (h : Matches n D g z) {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n + 1) :
    rho D i = (1 - g) * (1 - z i) := by
  simpa [rho, path_adjacent] using right_of_matches h hi (Nat.lt_succ_self i) (by omega : i + 1 ≤ n + 2)

theorem gap_of_matches {n : ℕ} {D : Data} {g : ℝ} {z : ℕ → ℝ}
    (h : Matches n D g z) {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) :
    gap n D i = 1 - z i := by
  rw [gap, ell_of_matches h hin, rho_of_matches h hi (by omega)]
  ring

end CycleCF
