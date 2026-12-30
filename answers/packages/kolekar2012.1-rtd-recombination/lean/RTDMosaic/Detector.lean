module

public import RTDMosaic.Decoded

@[expose] public section

noncomputable section
open Finset

namespace RTDMosaic

/-- `thm:detector` The gain has an exact formula in minority size and switch count. -/
theorem code_gain (K : ℕ) (hK : 1 ≤ K) (panel : Finset DNA)
    (τ : ℝ) (hτ : 0 ≤ τ) (hgap : 2*τ < discrepancy panel (blockU K) (blockV K))
    (n : ℕ) (z : ℕ → Bool) :
    gain (sampleLoss K panel (encode K n z)) τ n =
      discrepancy panel (blockU K) (blockV K) * minority n z - τ * (switches n z).card := by
  obtain ⟨y,hy⟩ := (optimum (sampleLoss K panel (encode K n z)) τ hτ n).2
  have he := encode_recovery K hK panel τ hτ hgap n z y hy
  have hzero : mismatches n z z = ∅ := by simp [mismatches]
  rw [gain,best_bool,←hy,objective_congr _ _ _ y z he,objective,code_data K hK,code_data K hK,
    code_data K hK,hzero,card_empty,Nat.cast_zero,mul_zero,zero_add,minority,Nat.cast_min,
    mul_min_of_nonneg _ _ (by linarith)]

theorem exact_signal {A : Type*} [DecidableEq A] [Fintype A] [Nonempty A]
    (c : ℕ → A → ℝ) (τ : ℝ) (hτ : 0 ≤ τ) (n : ℕ) (z : ℕ → A)
    (hfit : ∀ y, objective c τ n y = best (bellman c τ n) → ∀ i ≤ n, y i = z i) :
    0 < gain c τ n ↔ (switches n z).Nonempty := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨y,hy⟩ := (optimum c τ hτ n).2
    have he : ∀ i ≤ n, y i = z 0 := by
      intro i hi
      rw [hfit y hy i hi]
      symm
      exact constant_between n z 0 i (Nat.zero_le _) hi (fun b hb _ _ => hn ⟨b,hb⟩)
    rw [objective_congr c τ n y (fun _ => z 0) he,constant_cost] at hy
    rw [gain,sub_pos,←hy] at h
    exact (best_le (fun a => dataCost c n (fun _ => a)) (z 0)).not_gt h
  · intro h
    obtain ⟨a,ha⟩ := best_attains (fun a => dataCost c n (fun _ => a))
    have hu : best (bellman c τ n) ≤ dataCost c n (fun _ => a) := by
      simpa only [constant_cost] using (optimum c τ hτ n).1 (fun _ => a)
    rw [gain,ha,sub_pos]
    by_contra! hn
    have he := hfit (fun _ => a) (by rw [constant_cost];exact le_antisymm hn hu)
    rw [←switches_congr n (fun _ => a) z he] at h
    simp [switches] at h

/-- `thm:detector` Positive gain characterizes nonconstant histories on the coded family. -/
theorem exact_test (K : ℕ) (hK : 1 ≤ K) (panel : Finset DNA)
    (τ : ℝ) (hτ : 0 ≤ τ) (hgap : 2*τ < discrepancy panel (blockU K) (blockV K))
    (n : ℕ) (z : ℕ → Bool) :
    0 < gain (sampleLoss K panel (encode K n z)) τ n ↔ (switches n z).Nonempty := by
  exact exact_signal _ τ hτ n z (encode_recovery K hK panel τ hτ hgap n z)

/-- `prop:penalty` At or above the penalty threshold some optimum misses a true label. -/
theorem penalty_threshold (K : ℕ) (hK : 1 ≤ K) (panel : Finset DNA)
    (τ : ℝ) (hτ : 0 ≤ τ) (hgap : discrepancy panel (blockU K) (blockV K) ≤ 2*τ) :
    let z := fun i : ℕ => decide (i = 1)
    let c := sampleLoss K panel (encode K 2 z)
    ∃ y : ℕ → Bool, objective c τ 2 y = best (bellman c τ 2) ∧ ∃ i ≤ 2, y i ≠ z i := by
  let z := fun i : ℕ => decide (i = 1)
  let c := sampleLoss K panel (encode K 2 z)
  obtain ⟨y,hy⟩ := (optimum c τ hτ 2).2
  by_cases he : ∀ i ≤ 2, y i = z i
  · have hle : objective c τ 2 (fun _ => false) ≤ objective c τ 2 z := by
      have hm : (mismatches 2 z (fun _ => false)).card = 1 := by decide
      have hj : (switches 2 z).card = 2 := by decide
      have hz : (mismatches 2 z z).card = 0 := by simp [mismatches]
      rw [constant_cost,objective]
      dsimp only [c]
      rw [code_data K hK,code_data K hK,hm,hz,hj]
      norm_num
      linarith
    rw [objective_congr _ _ _ y z he] at hy
    exact ⟨fun _ => false,le_antisymm (hle.trans hy.le) ((optimum c τ hτ 2).1 _),
      1,by decide,by decide⟩
  · push Not at he
    exact ⟨y,hy,he⟩

end RTDMosaic
