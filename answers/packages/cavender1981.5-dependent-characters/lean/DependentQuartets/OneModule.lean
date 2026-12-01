module
public import DependentQuartets.HullBasics
@[expose] public noncomputable section
namespace DependentQuartets

theorem threshold_hull (B : Block) (k : ℕ) (hk : 1 ≤ k) (hb : k ≤ B.b) :
    hull B (fun d => if k ≤ d then (1:ℝ) else 0) = min 1 (B.b*B.q/k) := by
  have kpos : 0 < (k:ℝ) := by exact_mod_cast hk
  have bnonneg : 0 ≤ (B.b:ℝ) := Nat.cast_nonneg _
  have mean0 : 0 ≤ (B.b:ℝ)*B.q := mul_nonneg bnonneg B.pos
  have meanB : (B.b:ℝ)*B.q ≤ B.b := by nlinarith [B.atMostOne]
  have upper1 : hull B (fun d => if k ≤ d then (1:ℝ) else 0) ≤ 1 := by
    apply hull_le
    intro a c hac hc θ hθ mean
    have ha : (if k ≤ a then (1:ℝ) else 0) ≤ 1 := by split <;> norm_num
    have hcc : (if k ≤ c then (1:ℝ) else 0) ≤ 1 := by split <;> norm_num
    have h1 := mul_le_mul_of_nonneg_left ha (show 0 ≤ 1-θ by linarith [hθ.2])
    have h2 := mul_le_mul_of_nonneg_left hcc hθ.1
    nlinarith
  have upper2 : hull B (fun d => if k ≤ d then (1:ℝ) else 0) ≤ B.b*B.q/k := by
    apply hull_le
    intro a c hac hc θ hθ mean
    have point (d : ℕ) : (if k ≤ d then (1:ℝ) else 0)*(k:ℝ) ≤ d := by
      split_ifs with hd
      · simpa using (show (k:ℝ) ≤ d by exact_mod_cast hd)
      · simp
    apply (le_div_iff₀ kpos).2
    have h1 := mul_le_mul_of_nonneg_left (point a) (show 0 ≤ 1-θ by linarith [hθ.2])
    have h2 := mul_le_mul_of_nonneg_left (point c) hθ.1
    nlinarith
  apply le_antisymm (le_min upper1 upper2)
  by_cases small : (B.b:ℝ)*B.q ≤ k
  · have hθ : (B.b:ℝ)*B.q/k ∈ Set.Icc (0:ℝ) 1 :=
      ⟨div_nonneg mean0 kpos.le,(div_le_one kpos).2 small⟩
    have lower := hull_chord_le B (fun d => if k ≤ d then (1:ℝ) else 0)
      0 k (Nat.zero_le _) hb ((B.b:ℝ)*B.q/k) hθ (by field_simp; ring)
    have kn : ¬k ≤ 0 := by omega
    simpa [min_eq_right hθ.2,kn] using lower
  · have large : (k:ℝ) ≤ B.b*B.q := le_of_not_ge small
    have ratio : 1 ≤ (B.b:ℝ)*B.q/k := (one_le_div kpos).2 large
    rw [min_eq_left ratio]
    by_cases equal : k = B.b
    · have same : (B.b:ℝ)*B.q = k := by rw [equal] at large ⊢; exact le_antisymm meanB large
      have lower := hull_chord_le B (fun d => if k ≤ d then (1:ℝ) else 0)
        k k le_rfl hb 0 (by norm_num) (by simpa using same.symm)
      simpa using lower
    · have kb : (k:ℝ) < B.b := by exact_mod_cast (show k < B.b by omega)
      let θ := ((B.b:ℝ)*B.q-k)/(B.b-k)
      have den : 0 < (B.b:ℝ)-k := by linarith
      have hθ : θ ∈ Set.Icc (0:ℝ) 1 :=
        ⟨div_nonneg (by linarith) den.le,(div_le_one den).2 (by linarith)⟩
      have lower := hull_chord_le B (fun d => if k ≤ d then (1:ℝ) else 0)
        k B.b hb le_rfl θ hθ (by dsimp [θ]; field_simp; ring)
      simpa [hb] using lower

end DependentQuartets
