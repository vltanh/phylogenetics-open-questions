module
public import WindowEntropy.Binary
public import WindowEntropy.Aligned

/-! Binary strings, legal start positions and the exact column frequencies. -/
@[expose] public noncomputable section
namespace WindowEntropy
open Finset
variable {n m k d T r : ℕ} {G : Game n m k d} {P : Key n m k r → ℕ} {δ : ℝ}

theorem legal_positions (G : Game n m k d) (P : Key n m k r → ℕ) (hr : 0<r) (ht : 0<T)
    (s : Row n r → ℕ) :
    legal (encode G P T hr ht) (positions s) ↔ Admissible m k T s := by
  change (∀ i, positions s i + m*T ≤ (words G P T i).length) ↔ _
  simp only [words,List.length_map,List.length_range,positions,Admissible]
  constructor
  · intro h i
    simpa using h (numRow i)
  exact fun h i => h (numRow.symm i)

theorem get_word (G : Game n m k d) (P : Key n m k r → ℕ) (T : ℕ)
    (i : Row n r) (z : ℕ) (h : z < k*2*m*T) :
    (words G P T (numRow i))[z]? = some (bitSign (letter G P T i z)) := by
  simp [words,h]

theorem profile_bit (G : Game n m k d) (P : Key n m k r → ℕ) (hr : 0<r) (ht : 0<T)
    (s : Row n r → ℕ) (ok : Admissible m k T s) (j : Fin (m*T)) (a : Fin 2) :
    profile (encode G P T hr ht) (positions s) j a =
      (1 + (if a=0 then (1:ℝ) else -1) * (colSum G P T s j.val/((r:ℝ)*n)))/2 := by
  let v := if a=0 then (1:ℝ) else -1
  let F : Fin (r*n) → ℝ := fun i =>
    if (words G P T i)[positions s i+j.val]? = some a then 1 else 0
  have aux (i : Row n r) : F (numRow i) = (1+v*letter G P T i (s i+j.val))/2 := by
    have h : s i+j.val < k*2*m*T := by have := ok i; omega
    unfold F
    rw [show positions s (numRow i) = s i by simp [positions],get_word _ _ _ _ _ h]
    have he := letter_binary G P i ht h
    rcases eq_or_eq_neg_of_abs_eq he with he|he <;> fin_cases a <;> norm_num [bitSign,he,v]
  have hn := G.positive.1
  have pos : 0 < (r:ℝ)*n := by positivity
  have e : profile (encode G P T hr ht) (positions s) j a =
      (∑ i, F i)/((r:ℝ)*n) := by
    change ((univ.filter fun i => (words G P T i)[positions s i+j.val]?=some a).card:ℝ) /
      ((r*n:ℕ):ℝ) = _
    simp only [F,Finset.sum_boole,Nat.cast_mul]
  rw [e,←numRow.sum_comp F]
  simp_rw [aux]
  rw [←sum_div,sum_add_distrib,←mul_sum]
  simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_mul,mul_one,colSum,v]
  field_simp

theorem colSum_bound (G : Game n m k d) (P : Key n m k r → ℕ) (hr : 0<r) (ht : 0<T)
    (s : Row n r → ℕ) (ok : Admissible m k T s) (j : Fin (m*T)) :
    |colSum G P T s j.val/((r:ℝ)*n)| ≤ 1 := by
  have hn := G.positive.1
  have pos : 0 < (r:ℝ)*n := by positivity
  rw [abs_div,abs_of_pos pos,div_le_iff₀ pos,one_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have aux : ∀ i, |letter G P T i (s i+j.val)| = 1 :=
    fun i => letter_binary G P i ht (by have := ok i; omega)
  simp [aux]

theorem col_div (G : Game n m k d) (P : Key n m k r → ℕ) (hr : 0<r) (ht : 0<T)
    (s : Row n r → ℕ) (ok : Admissible m k T s) (j : Fin (m*T)) :
    kl (profile (encode G P T hr ht) (positions s) j) (fun _ : Fin 2 => (↑(1/2:ℚ):ℝ)) =
      H (colSum G P T s j.val/((r:ℝ)*n)) := by
  unfold kl
  rw [Fin.sum_univ_two,profile_bit G P hr ht s ok j,profile_bit G P hr ht s ok j]
  norm_num [H,sub_eq_add_neg]
  ring_nf

theorem power_information (G : Game n m k d) (P : Key n m k r → ℕ) (hr : 0<r) (ht : 0<T)
    (s : Row n r → ℕ) (ok : Admissible m k T s) :
    totalPower G P T s ≤ weight (encode G P T hr ht) * information (encode G P T hr ht) (positions s) ∧
    weight (encode G P T hr ht) * information (encode G P T hr ht) (positions s) ≤
      2*Real.log 2 * totalPower G P T s := by
  have hn := G.positive.1
  have pos : 0 < (r:ℝ)*n := by positivity
  have hl : 0 < ((m*T:ℕ):ℝ) * Real.log 2 := by have := G.positive.2.1; positivity
  have e : weight (encode G P T hr ht) * information (encode G P T hr ht) (positions s) =
      ∑ j : Fin (m*T), 2*((r:ℝ)*n)^2*H (colSum G P T s j.val/((r:ℝ)*n)) := by
    change 2*((↑(r*n:ℕ):ℝ)^2)*(((m*T:ℕ):ℝ)*Real.log 2) *
      ((∑ j : Fin (m*T), kl (profile (encode G P T hr ht) (positions s) j)
        (fun _ : Fin 2 => (↑(1/2:ℚ):ℝ)))/(((m*T:ℕ):ℝ)*Real.log 2)) = _
    rw [mul_assoc,mul_div_cancel₀ _ hl.ne',Nat.cast_mul,mul_sum]
    simp_rw [col_div G P hr ht s ok]
  have eq : totalPower G P T s = ∑ j : Fin (m*T), (colSum G P T s j.val)^2 :=
    (Fin.sum_univ_eq_sum_range (fun u => (colSum G P T s u)^2) _).symm
  rw [e,eq,mul_sum]
  constructor <;> apply sum_le_sum <;> intro j _
  · have b := (binary_bounds _ (colSum_bound G P hr ht s ok j)).1
    change _ ≤ H _ at b
    field_simp at b
    linarith
  have b := (binary_bounds _ (colSum_bound G P hr ht s ok j)).2
  change H _ ≤ _ at b
  field_simp at b
  linarith
end WindowEntropy
