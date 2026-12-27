module
public import WindowEntropy.Charges

/-! Power bounds for aligned starts and for arbitrary starts. -/
@[expose] public noncomputable section
namespace WindowEntropy
open Finset
variable {n m k d T r : ℕ} {G : Game n m k d} {P : Key n m k r → ℕ} {δ : ℝ}

theorem sum_chunks (m T : ℕ) (f : ℕ → ℝ) :
    ∑ u ∈ range (m*T), f u = ∑ v : Fin m, ∑ t ∈ range T, f (v.val*T+t) := by
  rw [Fin.sum_univ_eq_sum_range (fun v => ∑ t ∈ range T, f (v*T+t))]
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

theorem read_signal (good : GoodCode P T δ) (G : Game n m k d)
    (i : Row n r) (a : Fin k) (v : Fin m) {u : ℕ} (hu : u<T) :
    letter G P T i (startAt m T a + (v.val*T+u)) =
      signal (P (key G i ((a,0),v))) u := by
  rw [←add_assoc,←signal_start,letter_on G P i (x:=((a,0),v)) good.1
    (by unfold Covers; omega),Nat.add_sub_cancel_left]

theorem block_score (good : GoodCode P T δ) (G : Game n m k d)
    (i j : Row n r) (a b : Fin k) (v : Fin m) :
    T * common G i.2 j.2 a b v - δ*T ≤
      ∑ u ∈ range T, signal (P (key G i ((a,0),v))) u *
        signal (P (key G j ((b,0),v))) u := by
  have h := good.2.1
  by_cases e : key G i ((a,0),v) = key G j ((b,0),v)
  · rw [e]
    simp only [sq_signal,sum_const,card_range,nsmul_eq_mul,mul_one]
    rw [common_iff]
    split <;> nlinarith
  have aux : common G i.2 j.2 a b v = 0 := by
    rw [common_iff,ite_eq_right_iff]
    rintro ⟨hi,hj,he⟩
    exact (e (by simp [key,hi,hj,he])).elim
  have u := good.2.2.1
  obtain ⟨co,s,l⟩ := good.2.2.2 _ _ e
  have t := short_correlation _ _ 0 0 T T δ (u _) (u _) co le_rfl s l
  simpa [aux] using (abs_le.mp t).1

theorem dot_lower (good : GoodCode P T δ) (G : Game n m k d)
    (i j : Row n r) (a b : Fin k) :
    (T:ℝ) * (∑ v, common G i.2 j.2 a b v) - m*(δ*T) ≤
      dot G P T i j (startAt m T a) (startAt m T b) := by
  rw [dot,sum_chunks]
  have e : (m:ℝ)*(δ*T) = ∑ _ : Fin m, δ*T := by simp
  rw [e,mul_sum,←sum_sub_distrib]
  apply sum_le_sum
  intro v _
  refine (block_score good G i j a b v).trans (le_of_eq ?_)
  refine sum_congr rfl ?_
  intro u hu
  rw [read_signal good G i a v (mem_range.mp hu),read_signal good G j b v (mem_range.mp hu)]

theorem power_dot (G : Game n m k d) (P : Key n m k r → ℕ) (T : ℕ) (s : Row n r → ℕ) :
    totalPower G P T s = ∑ i, ∑ j, dot G P T i j (s i) (s j) := by
  unfold totalPower dot
  simp_rw [sq,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem power_yes (good : GoodCode P T δ) (G : Game n m k d) (h : Perfect G) :
    ∃ s : Row n r → ℕ, Admissible m k T s ∧
      (T:ℝ)*scale m d r - ((r:ℝ)*n)^2*(m*(δ*T)) ≤ totalPower G P T s := by
  obtain ⟨f,hf⟩ := coll_yes G h r
  refine ⟨_,aligned_ok f m T,?_⟩
  rw [power_dot]
  refine le_trans ?_ (sum_le_sum fun i _ => sum_le_sum fun j _ => dot_lower good G i j (f i) (f j))
  simp only [sum_sub_distrib,←mul_sum,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_mul]
  unfold coll at hf
  linarith [mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (α:=ℝ) T)]

theorem power_no (good : GoodCode P T δ) (G : Game n m k d) (ε : ℝ) (h : Sparse G ε)
    (s : Row n r → ℕ) :
    totalPower G P T s ≤ (T:ℝ)*(ε * scale m d r) +
      ((r:ℝ)*n)^2*((k*2*m:ℝ)^2*(δ*T)) + (r:ℝ)*n*(m*T) := by
  obtain ⟨f,hf⟩ := decode_rows G s T
  have cap := coll_no G ε h f
  rw [power_dot]
  refine le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ =>
    dot_cap (G:=G) (a:=f i) (b:=f j) good (hf i) (hf j)) ?_
  simp [sum_add_distrib,←mul_sum]
  unfold coll at cap
  linarith [mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg (α:=ℝ) T)]
end WindowEntropy
