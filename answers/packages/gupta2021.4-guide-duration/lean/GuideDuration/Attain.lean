module
public import GuideDuration.Mixture

@[expose] public noncomputable section
namespace GuideDuration
open Choice

private def row (a g b : ℚ) : Law
  | worst => a
  | guide => g
  | best => b

private lemma row_valid (a g b : ℚ) (ha : 0 ≤ a) (hg : 0 ≤ g) (hb : 0 ≤ b)
    (h : a + g + b = 1) : IsLaw (row a g b) := by
  constructor
  · intro i
    cases i
    · exact ha
    · exact hg
    · exact hb
  · have all : (Finset.univ : Finset Choice) = {worst,guide,best} := by decide
    simpa [all,row,add_assoc] using h

private lemma attain_both (q : ℚ) (m : Fin 3 → ℚ) (f : Fin 3 → Law) (l h : Fin 3 → Choice)
    (nonneg : ∀ i, 0 ≤ m i) (mass : ∑ i, m i = 1)
    (laws : ∀ i, IsLaw (f i))
    (left : ∀ i j, f i j ≤ f i (l i)) (right : ∀ i j, f i j ≤ f i (h i))
    (visit : ∀ j, (∑ i, m i * f i j) = meanVisit q j)
    (least : excess m l = leastRisk q) (most : excess m h = mostRisk q) :
    Attained q (leastRisk q) ∧ Attained q (mostRisk q) := by
  exact ⟨⟨m,f,l,⟨nonneg,mass,laws,left,visit⟩,least⟩,
    ⟨m,f,h,⟨nonneg,mass,laws,right,visit⟩,most⟩⟩

private lemma attain_best (q : ℚ) (lo : 0 ≤ q) (hi : q ≤ 1/6) :
    Attained q (leastRisk q) ∧ Attained q (mostRisk q) := by
  let a := meanVisit q worst
  let g := meanVisit q guide
  let b := meanVisit q best
  apply attain_both q ![b-a-g, 2*a, 2*g]
    ![row 0 0 1, row (1/2) 0 (1/2), row 0 (1/2) (1/2)]
    ![best,best,best] ![best,worst,guide]
  · intro i
    fin_cases i <;> norm_num [a,g,b,meanVisit] <;> linarith
  · norm_num [Fin.sum_univ_succ,a,g,b,meanVisit]
    ring
  · intro i
    fin_cases i <;> simp <;> apply row_valid <;> norm_num
  · intro i j
    fin_cases i <;> cases j <;> norm_num [row]
  · intro i j
    fin_cases i <;> cases j <;> norm_num [row]
  · intro j
    cases j <;> norm_num [Fin.sum_univ_succ,a,g,b,meanVisit,row] <;> ring
  · rw [leastRisk, max_eq_left (by linarith)]
    norm_num [excess, Fin.sum_univ_succ, a,g,b,meanVisit,exampleLaw]
    ring
  · rw [mostRisk, min_eq_right (by linarith : -1/50 + 18/25*q ≤ 3/5*q),
      min_eq_right (by linarith)]
    norm_num [excess, Fin.sum_univ_succ, a,g,b,meanVisit,exampleLaw]
    ring

private lemma attain_middle (q : ℚ) (lo : 1/6 ≤ q) (hi : q ≤ 1/3) :
    Attained q (leastRisk q) ∧ Attained q (mostRisk q) := by
  let a := meanVisit q worst
  let g := meanVisit q guide
  let b := meanVisit q best
  apply attain_both q ![2*(b-a), 2*(b-g), 3*(g-b+a)]
    ![row 0 (1/2) (1/2), row (1/2) 0 (1/2), row (1/3) (1/3) (1/3)]
    ![best,best,best] ![guide,worst,worst]
  · intro i
    fin_cases i <;> norm_num [a,g,b,meanVisit] <;> linarith
  · norm_num [Fin.sum_univ_succ,a,g,b,meanVisit]
    ring
  · intro i
    fin_cases i <;> simp <;> apply row_valid <;> norm_num
  · intro i j
    fin_cases i <;> cases j <;> norm_num [row]
  · intro i j
    fin_cases i <;> cases j <;> norm_num [row]
  · intro j
    cases j <;> norm_num [Fin.sum_univ_succ,a,g,b,meanVisit,row] <;> ring
  · rw [leastRisk, max_eq_left (by linarith)]
    norm_num [excess, Fin.sum_univ_succ, a,g,b,meanVisit,exampleLaw]
    ring
  · rw [mostRisk, min_eq_left (by linarith : 3/5*q ≤ -1/50 + 18/25*q),
      min_eq_right (by linarith)]
    norm_num [excess, Fin.sum_univ_succ, a,g,b,meanVisit,exampleLaw]
    ring

private lemma attain_worst (q : ℚ) (lo : 1/3 ≤ q) (hi : q ≤ 1) :
    Attained q (leastRisk q) ∧ Attained q (mostRisk q) := by
  let a := meanVisit q worst
  let g := meanVisit q guide
  let b := meanVisit q best
  apply attain_both q ![a-b, 2*(b-g), 3*g]
    ![row 1 0 0, row (1/2) 0 (1/2), row (1/3) (1/3) (1/3)]
    ![worst,best,best] ![worst,worst,worst]
  · intro i
    fin_cases i <;> norm_num [a,g,b,meanVisit] <;> linarith
  · norm_num [Fin.sum_univ_succ,a,g,b,meanVisit]
    ring
  · intro i
    fin_cases i <;> simp <;> apply row_valid <;> norm_num
  · intro i j
    fin_cases i <;> cases j <;> norm_num [row]
  · intro i j
    fin_cases i <;> cases j <;> norm_num [row]
  · intro j
    cases j <;> norm_num [Fin.sum_univ_succ,a,g,b,meanVisit,row] <;> ring
  · rw [leastRisk, max_eq_right (by linarith)]
    norm_num [excess, Fin.sum_univ_succ, a,g,b,meanVisit,exampleLaw]
    ring
  · rw [mostRisk, min_eq_left (le_min (by linarith) (by linarith))]
    norm_num [excess, Fin.sum_univ_succ, a,g,b,meanVisit,exampleLaw]
    ring

theorem envelope_attained (q : ℚ) (lo : 0 ≤ q) (hi : q ≤ 1) :
    Attained q (leastRisk q) ∧ Attained q (mostRisk q) := by
  rcases le_total q (1/6) with h | h
  · exact attain_best q lo h
  rcases le_total q (1/3) with k | k
  · exact attain_middle q h k
  · exact attain_worst q k hi

end GuideDuration
