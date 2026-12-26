module
public import ExcessFlow.Cuts
@[expose] public noncomputable section
namespace ExcessFlow
open Finset

theorem harmonic_bound (m d : ℕ) (near far : ℕ → ℕ)
    (sorted : Monotone near) (gap : ∀ i < m, far i ≤ near i + d)
    (radii : Finset ℕ) : ∑ r ∈ radii, score m r near far ≤ harmonic m * d := by
  unfold score harmonic
  rw [sum_comm,sum_mul]
  apply sum_le_sum
  intro i hi
  let hits := radii.filter (fun r => near i ≤ r ∧ r < far i)
  have hd : hits.card ≤ d := by
    rw [← card_range d]
    apply card_le_card_of_injOn (fun r => r - near i)
    · intro r hr
      apply mem_range.mpr
      dsimp
      have t := (mem_filter.mp hr).2
      have e := gap i (mem_range.mp hi)
      omega
    intro r hr q hq e
    have u := (mem_filter.mp hr).2
    have v := (mem_filter.mp hq).2
    dsimp at e
    omega
  rw [← sum_filter]
  calc
    _ ≤ ∑ _r ∈ hits, (1:ℝ)/(i+1) := by
      apply sum_le_sum
      intro r hr
      have e := (mem_filter.mp hr).2.1
      have sub : range (i+1) ⊆ (range m).filter (fun j => near j ≤ r) := by
        intro j hj
        have a := mem_range.mp hj
        have b := mem_range.mp hi
        exact mem_filter.mpr ⟨mem_range.mpr (by omega),(sorted (by omega : j ≤ i)).trans e⟩
      have v := card_le_card sub
      rw [card_range] at v
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast v)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hd) (by positivity)

theorem harmonic_pos (m : ℕ) (a : 1 ≤ m) : 1 ≤ harmonic m := by
  have h : (1:ℝ) = 1 / ((0:ℕ) + 1 : ℝ) := by norm_num
  rw [h]
  exact single_le_sum (f := fun i : ℕ => (1:ℝ)/(i+1)) (fun _ _ => by positivity)
    (mem_range.mpr a)

theorem radius_total {A : Type} [Fintype A] (m : ℕ) (radii : Finset ℕ)
    (w : A → ℝ) (d : A → ℕ) (near far : A → ℕ → ℕ)
    (pos : ∀ a, 0 ≤ w a) (sorted : ∀ a, Monotone (near a))
    (gap : ∀ a, ∀ i < m, far a i ≤ near a i + d a) :
    ∑ r ∈ radii, ∑ a, w a * score m r (near a) (far a) ≤
      harmonic m * ∑ a, w a * (d a : ℝ) := by
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro a _
  rw [← mul_sum,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (harmonic_bound _ _ _ _ (sorted a) (gap a) radii) (pos a)

theorem refinement (n : ℕ) (fine raw : ℕ → ℝ)
    (base : fine n = 0) (step : ∀ i < n, fine i ≤ raw i + fine (i+1)) :
    (∑ i ∈ range n, (2:ℝ)^i * fine i) + fine 0 ≤
      2 * ∑ i ∈ range n, (2:ℝ)^i * raw i := by
  have aux (j : ℕ) (h : j ≤ n) :
      (∑ i ∈ range j, (2:ℝ)^i * fine i) + fine 0 ≤
        2 * (∑ i ∈ range j, (2:ℝ)^i * raw i) + 2^j * fine j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have g := ih (by omega)
      have p := mul_le_mul_of_nonneg_left (step j h) (show 0 ≤ (2:ℝ)^j by positivity)
      rw [sum_range_succ,sum_range_succ,pow_succ]
      linarith only [g,p]
  simpa [base] using aux n le_rfl

theorem dyadic (n : ℕ) (bands : ℕ → Finset ℕ) (f : ℕ → ℝ) (raw : ℕ → ℝ)
    (dis : (↑(range n) : Set ℕ).PairwiseDisjoint bands)
    (sizes : ∀ i < n, (bands i).card = 2^i)
    (good : ∀ i < n, ∃ r ∈ bands i, raw i ≤ f r ∧ ∀ j ∈ bands i, f r ≤ f j) :
    (∑ i ∈ range n, (2:ℝ)^i * raw i) ≤ ∑ j ∈ (range n).biUnion bands, f j := by
  rw [sum_biUnion dis]
  apply sum_le_sum
  intro i hi
  obtain ⟨r,_,u,v⟩ := good i (mem_range.mp hi)
  have g := sum_le_sum (s := bands i) (fun j hj => u.trans (v j hj))
  simpa [sizes i (mem_range.mp hi)] using g

end ExcessFlow
