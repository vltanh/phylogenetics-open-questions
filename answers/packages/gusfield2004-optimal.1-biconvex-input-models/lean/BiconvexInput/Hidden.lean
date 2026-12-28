module

public import BiconvexInput.Exchange
public import BiconvexInput.Shift
public import BiconvexInput.Prefixes

@[expose] public section
namespace BiconvexInput
open Finset

private lemma scan_coupling {k : ℕ} (D : Scan k) (σ : Layout k) (i : Fin k) :
    1 ≤ seen D σ i none + bit (scanValue σ none D ≠ 24*k) +
      bit (scanValue σ (some i) D ≠ 24*k-1) := by
  have eq := missed_change D σ i
  have ne : 24*k ≠ 24*k-1 := by have := i.isLt; omega
  unfold seen bit
  split_ifs <;> norm_num
  grind

theorem required_hit {k : ℕ} {S : Type*} [Fintype S] (weight : S → ℝ)
    (hw : ∀ s, 0 ≤ weight s) (hsum : ∑ s, weight s = 1) (D : S → Scan k)
    (ε : ℝ) (σ : Layout k) (i : Fin k)
    (h : scanError weight D σ none (24*k) ≤ ε)
    (g : scanError weight D σ (some i) (24*k-1) ≤ ε) :
    1-2*ε ≤ ∑ s, weight s * seen (D s) σ i none := by
  have e := sum_le_sum (s := (univ : Finset S)) (fun s _ =>
    mul_le_mul_of_nonneg_left (scan_coupling (D s) σ i) (hw s))
  simp only [mul_one,mul_add,sum_add_distrib,hsum] at e
  unfold scanError expectation at h g
  linarith

theorem permutation_average {k : ℕ} {S : Type*} [Fintype S] (weight : S → ℝ)
    (hw : ∀ s, 0 ≤ weight s) (hsum : ∑ s, weight s = 1) (D : S → Scan k)
    (ε : ℝ) (h : ∀ σ, scanError weight D σ none (24*k) ≤ ε)
    (g : ∀ σ i, scanError weight D σ (some i) (24*k-1) ≤ ε) :
    Fintype.card (Layout k) * ((1-2*ε)*k*(k+2)) ≤
      2 * ∑ σ, scanCost weight D σ := by
  have lo := sum_le_sum (s := (univ : Finset (Layout k))) (fun σ _ =>
    sum_le_sum (s := (univ : Finset (Fin k))) (fun i _ =>
      required_hit weight hw hsum D ε σ i (h σ) (g σ i)))
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at lo
  have hi := sum_le_sum (s := (univ : Finset S)) (fun s _ =>
    mul_le_mul_of_nonneg_left (layout_bound (D s)) (hw s))
  simp_rw [← mul_assoc,mul_comm (weight _),mul_assoc,mul_sum] at hi
  calc
    _ = ((k:ℝ)+2) * (Fintype.card (Layout k) * (k * (1-2*ε))) := by ring
    _ ≤ ((k:ℝ)+2) * ∑ σ, ∑ i, ∑ s, weight s * seen (D s) σ i none :=
      mul_le_mul_of_nonneg_left lo (by positivity)
    _ = ∑ s, ∑ σ, ∑ i, ((k:ℝ)+2) * (weight s * seen (D s) σ i none) := by
      simp_rw [mul_sum]
      conv_lhs =>
        arg 2; ext σ
        rw [sum_comm]
      rw [sum_comm]
    _ ≤ ∑ s, ∑ σ, 2 * (weight s * ((trail σ (D s)).length : ℝ)) := hi
    _ = _ := by
      rw [sum_comm]
      simp only [scanCost,expectation,mul_sum]

theorem hidden_randomized {k : ℕ} {S : Type*} [Fintype S] (weight : S → ℝ)
    (hw : ∀ s, 0 ≤ weight s) (hsum : ∑ s, weight s = 1) (D : S → Scan k)
    (ε : ℝ) (h : ∀ σ, scanError weight D σ none (24*k) ≤ ε)
    (g : ∀ σ i, scanError weight D σ (some i) (24*k-1) ≤ ε) :
    ∃ σ, (1-2*ε)*k*(k+2)/2 ≤ scanCost weight D σ := by
  obtain ⟨σ,_,best⟩ := exists_max_image univ (scanCost weight D) univ_nonempty
  have hi := sum_le_sum (s := (univ : Finset (Layout k))) best
  rw [sum_const,card_univ,nsmul_eq_mul] at hi
  have low := permutation_average weight hw hsum D ε h g
  have pos : 0 < (Fintype.card (Layout k) : ℝ) := by positivity
  refine ⟨σ,le_of_mul_le_mul_left ?_ pos⟩
  linarith

theorem hidden_deterministic {k : ℕ} (D : Scan k)
    (h : ∀ σ, scanValue σ none D = 24*k)
    (g : ∀ σ i, scanValue σ (some i) D = 24*k-1) :
    ∃ σ, (k:ℝ)*(k+2)/2 ≤ ((trail σ D).length : ℝ) := by
  have low := hidden_randomized (fun _ : Unit => (1:ℝ)) (by simp) (by simp) (fun _ => D)
    0 (by simp [scanError,expectation,bit,h]) (by simp [scanError,expectation,bit,g])
  simpa [scanCost,expectation] using low

end BiconvexInput
