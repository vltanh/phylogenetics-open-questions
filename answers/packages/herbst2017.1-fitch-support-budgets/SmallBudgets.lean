import AlphabetBounds
namespace SupportBudgets

private theorem step {r n v : ℕ} (i : Fin (n+1))
    (upper : ∀ j : Fin (n+1), join r (height r j.val) (height r (n-j.val)) ≤ v)
    (lower : v ≤ join r (height r i.val) (height r (n-i.val))) : height r (n+1) = v := by
  rw [height]
  exact le_antisymm (Finset.sup_le (fun j _ => upper j))
    (lower.trans (Finset.le_sup (s := Finset.univ) (f := fun j : Fin (n+1) => join r (height r j.val) (height r (n-j.val))) (Finset.mem_univ i)))

/-- The six closed cutoffs in the paper, for every even alphabet. -/
theorem first_six (p : ℕ) :
    height (2*p) 0 = 0 ∧ height (2*p) 1 = p ∧ height (2*p) 2 = (3*p+1)/2 ∧
    height (2*p) 3 = 2*p ∧ height (2*p) 4 = (9*p+3)/4 ∧ height (2*p) 5 = (5*p+1)/2 := by
  have h0 : height (2*p) 0 = 0 := by rw [height]
  have h1 : height (2*p) 1 = p := by
    apply step (n:=0) 0
    · intro j; fin_cases j; norm_num [h0,join,Fin.isValue]; omega
    · norm_num [h0,join]; omega
  have h2 : height (2*p) 2 = (3*p+1)/2 := by
    apply step (n:=1) 0
    · intro j; fin_cases j <;> norm_num [h0,h1,join,Fin.isValue] <;> omega
    · norm_num [h0,h1,join]; omega
  have h3 : height (2*p) 3 = 2*p := by
    apply step (n:=2) 1
    · intro j; fin_cases j <;> norm_num [h0,h1,h2,join,Fin.isValue]; omega
    · norm_num [h0,h1,join]; omega
  have h4 : height (2*p) 4 = (9*p+3)/4 := by
    apply step (n:=3) 1
    · intro j; fin_cases j <;> norm_num [h0,h1,h2,h3,join,Fin.isValue] <;> omega
    · norm_num [h0,h1,h2,join]; omega
  have h5 : height (2*p) 5 = (5*p+1)/2 := by
    apply step (n:=4) 1
    · intro j; fin_cases j <;> norm_num [h0,h1,h2,h3,h4,join,Fin.isValue] <;> omega
    · norm_num [h0,h1,h2,h3,join]; omega
  exact ⟨h0,h1,h2,h3,h4,h5⟩

end SupportBudgets
