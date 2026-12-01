import Distique.Stability
namespace Distique
open Finset
noncomputable section

/-- The first strict gap for the fully positive tree, not for an assumed table. -/
theorem first_positive_gap {m a b : ℕ} {t : ℝ} (hm : 4 ≤ m) (ht : 0 < t)
    (ha : a < 2*m) (hb : b < 2*m) (hab : a<b) (hne : (a,b) ≠ (0,1)) :
    nj (taxa m) (average m t (eps m t)) 0 1 + (47/25 : ℝ)*t ≤
      nj (taxa m) (average m t (eps m t)) a b := by
  have hmR : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have h0 : 0 ∈ taxa m := by simp [taxa]; omega
  have h1 : 1 ∈ taxa m := by simp [taxa]; omega
  have haMem : a ∈ taxa m := by simpa [taxa] using ha
  have hbMem : b ∈ taxa m := by simpa [taxa] using hb
  have hc : 2 ≤ (taxa m).card := by simp [taxa]; omega
  have hnear := actual_near_base hm ht
  have hbudget := eta_budgets hm ht.le
  have hRef := abs_le.mp (nj_near hbudget.1 hc hnear h0 h1)
  have hPair := abs_le.mp (nj_near hbudget.1 hc hnear haMem hbMem)
  have hGap := first_base_gap hm ht.le (f_nonneg ht.le) ha hb hab hne
  have hcNat : (taxa m).card = 2*m := card_range (2*m)
  rw [hcNat] at hRef hPair
  push_cast at hRef hPair
  nlinarith only [hRef.2, hPair.1, hGap, hbudget.2.1]

/-- Every other second pair is separated from a wrong pair by a fixed positive gap. -/
theorem second_positive_gap {m a b : ℕ} {t : ℝ} (hm : 4 ≤ m) (ht : 0 < t)
    (ha : a ∈ joinedTaxa m) (hb : b ∈ joinedTaxa m) (hab : a<b)
    (hwrong : ¬wrongSecond m a b) :
    nj (joinedTaxa m) (join m (average m t (eps m t))) (2*m) (2*m-2) +
      (73/150 : ℝ)*t ≤ nj (joinedTaxa m) (join m (average m t (eps m t))) a b := by
  have hmR : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hbudget := eta_budgets hm ht.le
  have hnear := join_near hm hbudget.1 (actual_near_base hm ht)
  have hrad : 0 ≤ 3*eta m t/2 := by linarith [hbudget.1]
  have hc : 2 ≤ (joinedTaxa m).card := by rw [joined_card hm]; omega
  have hn : 2*m ∈ joinedTaxa m := by simp [joinedTaxa]
  have hy : 2*m-2 ∈ joinedTaxa m := by rw [joined_mem hm]; right; omega
  have hRef := abs_le.mp (nj_near hrad hc hnear hn hy)
  have hPair := abs_le.mp (nj_near hrad hc hnear ha hb)
  have hGap := second_base_gap (g := f t) hm ht.le ha hb hab hwrong
  have hGamma := (gamma_bound hm ht.le).2
  have hcR : ((joinedTaxa m).card : ℝ)=(2*m-1 : ℝ) := by
    rw [joined_card hm, Nat.cast_sub (by omega : 1 ≤ 2*m)]
    push_cast; ring
  rw [hcR] at hRef hPair
  nlinarith only [hRef.2, hPair.1, hGap, hGamma, hbudget.1, hbudget.2.2]

/-- Quantitative comparisons imply the actual, unordered NJ minimizer claims. -/
theorem nj_choices {m a b : ℕ} {t : ℝ} (hm : 4 ≤ m) (ht : 0<t) :
    (IsNJMinimum (taxa m) (average m t (eps m t)) a b →
      ((a=0 ∧ b=1) ∨ (a=1 ∧ b=0))) ∧
    (IsNJMinimum (joinedTaxa m) (join m (average m t (eps m t))) a b →
      wrongSecond m a b) := by
  have hsym := average_symm m t (eps m t)
  have hjoinSym := join_symm m (average m t (eps m t)) hsym
  have h0 : 0 ∈ taxa m := by simp [taxa]; omega
  have h1 : 1 ∈ taxa m := by simp [taxa]; omega
  have hn : 2*m ∈ joinedTaxa m := by simp [joinedTaxa]
  have hy : 2*m-2 ∈ joinedTaxa m := by rw [joined_mem hm]; right; omega
  constructor
  · rintro ⟨ha, hb, hab, hmin⟩
    have ha' : a<2*m := by simpa [taxa] using ha
    have hb' : b<2*m := by simpa [taxa] using hb
    have hbound := hmin 0 h0 1 h1 (by decide)
    by_contra hbad
    by_cases horder : a<b
    · have hne : (a,b) ≠ (0,1) := by intro he; cases he; simp at hbad
      have := first_positive_gap hm ht ha' hb' horder hne
      linarith
    · have horder' : b<a := by omega
      have hne : (b,a) ≠ (0,1) := by intro he; cases he; simp at hbad
      have hh := first_positive_gap hm ht hb' ha' horder' hne
      rw [nj_symm _ _ hsym b a] at hh
      linarith
  · rintro ⟨ha, hb, hab, hmin⟩
    have hbound := hmin (2*m) hn (2*m-2) hy (by omega)
    by_contra hbad
    by_cases horder : a<b
    · have := second_positive_gap hm ht ha hb horder hbad
      linarith
    · have horder' : b<a := by omega
      have hbad' : ¬wrongSecond m b a := by simpa [wrongSecond, or_comm] using hbad
      have hh := second_positive_gap hm ht hb ha horder' hbad'
      rw [nj_symm _ _ hjoinSym b a] at hh
      linarith

/-- Each possible second merge forces a quartet incompatible with the caterpillar. -/
theorem wrong_quartets {m : ℕ} (hm : 4 ≤ m) :
    ¬quartetMatch 0 (2*m-2) 2 (2*m-1) ∧
    ¬quartetMatch 0 (2*m-1) 2 (2*m-2) ∧
    quartetMatch 0 2 (2*m-2) (2*m-1) := by
  unfold quartetMatch
  constructor
  · simp only [max_lt_iff, lt_min_iff]
    omega
  constructor <;> simp only [max_lt_iff, lt_min_iff] <;> omega

lemma retained_mem {F : Finset (Finset ℕ)} {C : Finset ℕ} (h : C∈F)
    (later : List (Finset ℕ)) : C ∈ retain F later := by
  induction later generalizing F with
  | nil => simpa [retain] using h
  | cons A tail ih =>
    simpa [retain, List.foldl_cons] using ih (F := insert A F) (mem_insert_of_mem h)

lemma wrong_split_incompatible {m j : ℕ} (hm : 4 ≤ m)
    (hj : j=2*m-2 ∨ j=2*m-1) {F : Finset (Finset ℕ)} (hF : wrongSide j ∈ F) :
    ¬SameQuartets m F := by
  intro hsame
  rcases hj with hj | hj
  · subst j
    have hv : ValidFour m 0 (2*m-2) 2 (2*m-1) := by unfold ValidFour; omega
    have hd : displays F 0 (2*m-2) 2 (2*m-1) := by
      refine ⟨wrongSide (2*m-2), hF, Or.inl ?_⟩
      simp only [wrongSide, mem_insert, mem_singleton]
      norm_num <;> omega
    exact (wrong_quartets hm).1 ((hsame _ _ _ _ hv).mp hd)
  · subst j
    have hv : ValidFour m 0 (2*m-1) 2 (2*m-2) := by unfold ValidFour; omega
    have hd : displays F 0 (2*m-1) 2 (2*m-2) := by
      refine ⟨wrongSide (2*m-1), hF, Or.inl ?_⟩
      simp only [wrongSide, mem_insert, mem_singleton]
      norm_num <;> omega
    exact (wrong_quartets hm).2.1 ((hsame _ _ _ _ hv).mp hd)

/-- Every later agglomerative completion retains the wrong quartet. -/
theorem all_completions_wrong {m j : ℕ} (hm : 4 ≤ m)
    (hj : j=2*m-2 ∨ j=2*m-1) (later : List (Finset ℕ)) :
    ¬SameQuartets m (retain {wrongSide j} later) := by
  apply wrong_split_incompatible hm hj
  exact retained_mem (by simp) later

/-- All substantive hypotheses are m>=4 and t>0. The data and all operations are explicit. -/
theorem population_counterexample {m : ℕ} {t : ℝ} (hm : 4 ≤ m) (ht : 0<t) :
    (0 < eps m t ∧ eps m t < t) ∧
    (∀ a b, a<2*m → b<2*m → a<b → (a,b)≠(0,1) →
      nj (taxa m) (average m t (eps m t)) 0 1 <
        nj (taxa m) (average m t (eps m t)) a b) ∧
    (∀ a b, a ∈ joinedTaxa m → b ∈ joinedTaxa m → a<b → ¬wrongSecond m a b →
      nj (joinedTaxa m) (join m (average m t (eps m t))) (2*m) (2*m-2) <
        nj (joinedTaxa m) (join m (average m t (eps m t))) a b) ∧
    (¬quartetMatch 0 (2*m-2) 2 (2*m-1) ∧
      ¬quartetMatch 0 (2*m-1) 2 (2*m-2) ∧
      quartetMatch 0 2 (2*m-2) (2*m-1)) := by
  refine ⟨epsilon_positive hm ht, ?_, ?_, wrong_quartets hm⟩
  · intro a b ha hb hab hne
    have := first_positive_gap hm ht ha hb hab hne
    linarith
  · intro a b ha hb hab hwrong
    have := second_positive_gap hm ht ha hb hab hwrong
    linarith

end
end Distique
