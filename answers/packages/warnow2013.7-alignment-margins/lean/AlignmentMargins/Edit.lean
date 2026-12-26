module
public import AlignmentMargins.Scan
public import AlignmentMargins.Shift
public import AlignmentMargins.Reference

@[expose] public section

open AlignmentMargins Finset Filter
namespace AlignmentMarginsProof

/-- `lem:block` The signed change against a repeated state. -/
lemma block_direction (q : ℕ) (_hq : 2 ≤ q) (A B : Fin q) (hne : A ≠ B)
    (flag : Bool) :
    let repeated := if flag then A else B
    score A repeated - (score A repeated + score B repeated) = blockChange q flag := by
  cases flag <;> simp [score,blockChange,hne.symm]
  ring

namespace Block

variable {n q m : ℕ}

noncomputable def align (A B : Fin q) (w : (Fin n → Bool) → ℝ) (ν : ℝ) (m : ℕ)
    (rows : Fin (n+1) → Fin (2*m) → Fin q) : Table (Fin (n+1)) (2*m) :=
  shifted 0 (chosen A B rows (quota w ν m))

lemma enough {M : Model (n+1)} {stream : ℕ → Fin (n+1) → Fin q}
    (hr : regular M stream) {A B : Fin q} {ν : ℝ} (hν : 0 ≤ ν)
    (hp : ∀ x y : Fin (n+1) → Fin q, ν < siteMass M x * siteMass M y)
    {w : (Fin n → Bool) → ℝ} (hw : ∀ σ, 0 ≤ w σ) (h1 : ∑ σ, w σ = 1) :
    ∀ᶠ m in atTop, ample A B (toRows stream (2*m)) (quota w ν m) := by
  unfold ample
  rw [eventually_all]
  intro σ
  have hf := hr.2 (pattern A B A σ) (pattern A B B σ)
  have hw' : w σ ≤ 1 := (single_le_sum (fun i _ => hw i) (mem_univ σ)).trans_eq h1
  have h := (quota_limit hw h1 hν σ).eventually_lt hf
    ((mul_le_of_le_one_right hν hw').trans_lt (hp _ _))
  filter_upwards [h,eventually_gt_atTop 0] with m hm hpos
  rw [← occurrences_eq] at hm
  have h' := (div_lt_div_iff_of_pos_right (by positivity : (0:ℝ) < m)).mp hm
  exact_mod_cast h'.le

lemma selected_score {A B : Fin q} (hq : 2 ≤ q) (hAB : A ≠ B)
    {rows : Fin (n+1) → Fin (2*m) → Fin q} {k : (Fin n → Bool) → ℕ}
    (h : ample A B rows k) (i : Fin n) :
    pairedScore rows (shifted 0 (chosen A B rows k)) 0 i.succ =
      ((∑ j, score (rows 0 j) (rows i.succ j)) +
        (∑ σ, (k σ:ℝ) * blockChange q (σ i))) / ((2*m:ℕ) - ((∑ σ, k σ : ℕ):ℝ)) := by
  rw [shifted_sum _ _ _ _ (Fin.succ_ne_zero i).symm, chosen_card hAB h]
  simp only [true_or,ite_true]
  congr 2
  rw [chosen,sum_biUnion (select_disjoint hAB rows k)]
  apply sum_congr rfl
  intro σ _
  rw [← select_card h σ,← nsmul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro b hb
  obtain ⟨h1,h2⟩ := select_in hb
  have hx := congrFun h1 0
  have hy := congrFun h2 0
  have hx' := congrFun h1 i.succ
  have hy' := congrFun h2 i.succ
  simp only [pattern,rowsAt,Fin.cases_zero,Fin.cases_succ] at hx hy hx' hy'
  rw [hx,hy,hx',hy',sub_sub]
  exact block_direction q hq A B hAB (σ i)

lemma reversed_score (rows : Fin (n+1) → Fin (2*m) → Fin q) (s : Finset (Fin m))
    (i : Fin n) : pairedScore rows (shifted 0 s) i.succ 0 =
      pairedScore rows (shifted 0 s) 0 i.succ := by
  rw [shifted_sum _ _ _ _ (Fin.succ_ne_zero i), shifted_sum _ _ _ _ (Fin.succ_ne_zero i).symm]
  have hs (x y : Fin q) : score x y = score y x := by simp [score,eq_comm]
  simp only [Fin.succ_ne_zero,ite_false,ite_true,or_true,true_or,hs (rows i.succ _)]

lemma unshifted_score (rows : Fin (n+1) → Fin (2*m) → Fin q) (s : Finset (Fin m))
    (i j : Fin n) (h : i.succ ≠ j.succ) : pairedScore rows (shifted 0 s) i.succ j.succ =
      (∑ k, score (rows i.succ k) (rows j.succ k)) / (2*m:ℕ) := by
  rw [shifted_sum _ _ _ _ h]
  simp

end Block
end AlignmentMarginsProof
