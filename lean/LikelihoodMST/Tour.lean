module

public import LikelihoodMST.Allocation

@[expose] public noncomputable section

namespace LikelihoodMST

/-- Bound for blocks of load at most two. Paper `eq:tourcost`. -/
theorem tour_bound {I E A J : Type} [Fintype I] [Fintype E] [Fintype A] [Fintype J]
    [DecidableEq I] [DecidableEq E] [DecidableEq A]
    (K : E → A → A → ℝ) (hK : Balanced K) (X : J → I → A) (i : I) (u : Tree I E)
    (h : ∀ j, 0 < mass K (X j) Finset.univ (.join (.here i) u))
    (m : ℕ) (hm : 2 ≤ m) (blocks : Fin m → Finset I)
    (hload : ∀ e : E, (Finset.univ.filter fun z =>
      e ∈ spanEdges (blocks z) (.join (.here i) u)).card ≤ 2)
    (c : Fin m → ℝ) (hc : ∀ z, c z ≤ loss K X (blocks z) (.join (.here i) u))
    (out root : ℝ) (hroot : 0 ≤ root)
    (hmin : ∀ j, out ≤ ∑ z ∈ Finset.univ.erase j, c z) :
    out ≤ factor m * loss K X Finset.univ (.join (.here i) u) ∧
    out + root ≤ factor m * (loss K X Finset.univ (.join (.here i) u) + root) := by
  let t := Tree.join (.here i) u
  obtain ⟨w, hw⟩ := allocate K hK X i u h
  have total : (∑ z, c z) ≤ 2 * loss K X Finset.univ t := by
    let D (e : E) := Finset.univ.filter fun z => e ∈ spanEdges (blocks z) t
    calc
      _ ≤ ∑ z, ∑ e ∈ spanEdges (blocks z) t, w e :=
        Finset.sum_le_sum fun z _ => (hc z).trans (hw.2.2 (blocks z))
      _ = ∑ e, ∑ _z ∈ D e, w e := by
        simp only [D, Finset.sum_filter]
        conv_rhs => rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun z _ => by
          rw [← Finset.sum_filter]
          simp
      _ ≤ ∑ e, 2 * w e := by
        apply Finset.sum_le_sum
        intro e _
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hload e) (hw.1 e)
      _ = _ := by rw [← Finset.mul_sum, hw.2.1]
  have mpos : 0 < m := by omega
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, mpos⟩, Finset.mem_univ _⟩
  obtain ⟨z, hz, best⟩ := Finset.exists_max_image _ c hne
  have hmr : 2 ≤ (m : ℝ) := by exact_mod_cast hm
  have havg : (∑ j, c j) / (m : ℝ) ≤ c z := by
    rw [div_le_iff₀ (by linarith : 0 < (m : ℝ)), mul_comm]
    calc
      _ ≤ ∑ _j : Fin m, c z := Finset.sum_le_sum best
      _ = _ := by simp [nsmul_eq_mul]
  have hhalf : 1 / (m : ℝ) ≤ 1 / 2 :=
    (div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)
  have direct : out ≤ factor m * loss K X Finset.univ t := calc
    _ ≤ ∑ j ∈ Finset.univ.erase z, c j := hmin z
    _ ≤ (1 - 1 / (m : ℝ)) * ∑ j, c j := by
      rw [sub_mul, one_mul, one_div_mul_eq_div]
      linarith [Finset.sum_erase_add (s := Finset.univ) c hz]
    _ ≤ (1 - 1 / (m : ℝ)) * (2 * loss K X Finset.univ t) :=
      mul_le_mul_of_nonneg_left total (by linarith)
    _ = _ := by unfold factor; ring
  refine ⟨direct, ?_⟩
  rw [mul_add]
  exact add_le_add direct (le_mul_of_one_le_left hroot (by unfold factor; linarith))

end LikelihoodMST
