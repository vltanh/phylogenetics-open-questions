module
public import AlignmentScores.TriangleCard
public import AlignmentScores.TriangleWidth

@[expose] public noncomputable section
namespace AlignmentScoresProof
open AlignmentScores Finset

variable {n d : ℕ}

lemma mismatched_pairs (a : Placement n d) (j : Fin d)
    (h : ¬ ∀ i k, a.place i j = a.place k j) :
    recovered a j + (n-1) ≤ (PairIndex n).card := by
  push Not at h
  obtain ⟨i,k,hik⟩ := h
  let P (u : Fin n) := a.place i j = a.place u j
  let B := univ.filter P
  let C := univ.filter fun u => ¬ P u
  have hb : 1 ≤ B.card := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have hc : 1 ≤ C.card := card_pos.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,hik⟩⟩
  have hbc : B.card + C.card = n := by
    simpa [B,C] using card_filter_add_card_filter_not (s := univ) P
  have hm : n-1 ≤ B.card * C.card := by
    have hmul : 0 ≤ ((B.card:ℤ)-1)*((C.card:ℤ)-1) :=
      mul_nonneg (by omega) (by omega)
    have hsum : (n:ℤ) - 1 ≤ (B.card:ℤ)*C.card := by
      have h' : (B.card:ℤ)+C.card = n := by exact_mod_cast hbc
      linarith
    have hnn : 1 ≤ n := by omega
    exact_mod_cast (show ((n-1:ℕ):ℤ) ≤ (B.card:ℤ)*C.card by
      rw [Nat.cast_sub hnn,Nat.cast_one]; exact hsum)
  rw [← card_filter_add_card_filter_not (s := PairIndex n)
    (fun q => a.place q.1 j = a.place q.2 j)]
  apply Nat.add_le_add_left
  apply hm.trans
  rw [show B.card*C.card = _ from (pair_cut_count P).symm]
  apply card_le_card
  intro q hq
  obtain ⟨hq,he⟩ := mem_filter.mp hq
  refine mem_filter.mpr ⟨hq,fun hh => he ?_⟩
  simp [P,hh]

lemma column_triangle (a : Placement n d) (hn : 2 ≤ n) (j : Fin d) :
    let c : ℝ := if ∀ i k, a.place i j = a.place k j then 1 else 0
    c ≤ (recovered a j:ℝ) / (PairIndex n).card ∧
    (recovered a j:ℝ) / (PairIndex n).card ≤ c + (1-c) * (((n:ℝ)-2)/n) := by
  have hp : (0:ℝ) < (PairIndex n).card := by exact_mod_cast pair_count_pos hn
  dsimp only
  split
  · rename_i h
    have he : recovered a j = (PairIndex n).card :=
      card_filter_eq_iff.mpr fun q _ => h _ _
    simp [he,div_self hp.ne']
  rename_i h
  have hu : (recovered a j:ℝ) + ((n:ℝ)-1) ≤ (PairIndex n).card := by
    have hh : (recovered a j:ℝ) + ((n-1:ℕ):ℝ) ≤ (PairIndex n).card := by
      exact_mod_cast mismatched_pairs a j h
    rwa [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at hh
  simp only [sub_zero,one_mul,zero_add]
  refine ⟨by positivity,(div_le_iff₀ hp).mpr ?_⟩
  rw [← pair_uncut_real hn]
  linarith

lemma score_triangle_general (a : Placement n d) (hn : 2 ≤ n) :
    0 ≤ colScore a ∧ colScore a ≤ pairRecall a ∧
      pairRecall a ≤ colScore a + (1 - colScore a) * ((n : ℝ) - 2) / n := by
  by_cases hd : d = 0
  · subst d
    have h : (2:ℝ) ≤ n := by exact_mod_cast hn
    simp [colScore,pairRecall]
    exact div_nonneg (sub_nonneg.mpr h) (by positivity)
  let c (j : Fin d) : ℝ := if ∀ i k, a.place i j = a.place k j then 1 else 0
  let r (j : Fin d) : ℝ := (recovered a j:ℝ) / (PairIndex n).card
  have hd' : 0 < (d:ℝ) := by positivity
  have hc : colScore a = (∑ j, c j) / d := by simp [colScore,c,sum_boole]
  have hr : pairRecall a = (∑ j, r j) / d := by
    unfold r
    rw [pairRecall,Nat.cast_mul,mul_comm (d:ℝ),← sum_div,div_div]
  have hlo : (∑ j, c j) ≤ ∑ j, r j :=
    sum_le_sum fun j _ => (column_triangle a hn j).1
  have hhi : (∑ j, r j) ≤ ∑ j, (c j + (1-c j) * (((n:ℝ)-2)/n)) :=
    sum_le_sum fun j _ => (column_triangle a hn j).2
  refine ⟨by unfold colScore; positivity,?_,?_⟩
  · rw [hc,hr]
    exact div_le_div_of_nonneg_right hlo hd'.le
  rw [hc,hr]
  apply (div_le_div_of_nonneg_right hhi hd'.le).trans
  rw [sum_add_distrib,← sum_mul,sum_sub_distrib]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  field_simp
  exact le_of_eq (by ring)

/-- The pair-recovery triangle (`thm:triangle`). -/
theorem score_triangle {n d : ℕ} (a : Placement n d) (hn : 4 ≤ n) (_hd : 0 < d) :
    0 ≤ colScore a ∧ colScore a ≤ pairRecall a ∧
      pairRecall a ≤ colScore a + (1 - colScore a) * ((n : ℝ) - 2) / n := by
  exact score_triangle_general a (by omega)

lemma recovered_le_candidates (a : Placement n d) :
    (∑ j : Fin d, recovered a j) ≤ candidatePairs a := by
  simp only [recovered,card_filter,candidatePairs]
  rw [sum_comm]
  apply sum_le_sum
  intro q _
  apply sum_le_sum
  intro j _
  split
  · rename_i h
    exact le_trans (by rw [ite_eq_left h])
      (single_le_sum (f := fun t => if a.place q.1 j = a.place q.2 t then 1 else 0)
        (fun _ _ => Nat.zero_le _) (mem_univ j))
  exact Nat.zero_le _

lemma precision_width {n d : ℕ} (a : Placement n d) (hd : 0 < d) (hn : 2 ≤ n) :
    0 ≤ pairPrecision a - pairRecall a ∧
    pairPrecision a - pairRecall a ≤ ((a.width - d : ℕ) : ℝ) / d := by
  let R := ∑ j : Fin d, (recovered a j : ℝ)
  let M := (candidatePairs a : ℝ)
  let P := ((PairIndex n).card : ℝ)
  let W := ((a.width - d : ℕ) : ℝ)
  have hp : 0 < P := by unfold P; exact_mod_cast pair_count_pos hn
  have hr : 0 ≤ R := by unfold R; positivity
  have hrm : R ≤ M := by unfold R M; exact_mod_cast recovered_le_candidates a
  have hm : M ≤ d*P := by unfold M P; exact_mod_cast (candidate_bounds a).1
  have hw : d*P ≤ M + W*P := by unfold M P W; exact_mod_cast (candidate_bounds a).2
  have he : pairRecall a = R / ((d:ℝ)*P) := by rw [pairRecall,Nat.cast_mul]
  rw [he]
  change 0 ≤ R/M - R/(d*P) ∧ R/M - R/(d*P) ≤ W/d
  rcases (hr.trans hrm).eq_or_lt with h|h
  · have hR : R = 0 := le_antisymm (hrm.trans h.ge) hr
    rw [hR,zero_div,zero_div,sub_zero]
    exact ⟨le_rfl,by unfold W; positivity⟩
  have ht : 0 < (d:ℝ)*P := by positivity
  have hi : R/M ≤ 1 := (div_le_iff₀ h).mpr (by simpa using hrm)
  have hz : 0 ≤ 1 - M / ((d:ℝ)*P) := sub_nonneg.mpr ((div_le_iff₀ ht).mpr (by simpa using hm))
  have eq : R/M - R/(d*P) = R/M * (1 - M/(d*P)) := by field_simp
  rw [eq]
  refine ⟨mul_nonneg (div_nonneg hr h.le) hz,(mul_le_of_le_one_left hz hi).trans ?_⟩
  rw [sub_le_iff_le_add,← mul_div_mul_right W (d:ℝ) hp.ne',← add_div]
  exact (le_div_iff₀ ht).mpr (by linarith)

/-- The width excess controls the precision and recall gap (`thm:triangle`). -/
theorem precision_dev {n d : ℕ} (a : Placement n d) (hd : 0 < d) (hn : 2 ≤ n) :
    |pairPrecision a - pairRecall a| ≤ ((a.width - d : ℕ) : ℝ) / d := by
  rw [abs_of_nonneg (precision_width a hd hn).1]
  exact (precision_width a hd hn).2

end AlignmentScoresProof
