module

public import IndependentSwitching.ReducedDefs
public import IndependentSwitching.Cutoff

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace IndependentSwitching

variable {S F G A : Type*} [Fintype S] [Fintype F] [Fintype G] [Fintype A]
variable [Nonempty F] [Nonempty G]

theorem averaged_separated (M : Model (S × F) A) (hd : distinguishable M) :
    Function.Injective (averagedRows M) := by
  intro s t h
  by_contra hn
  obtain ⟨f,hf⟩ := hd s t hn
  have expand (u : S) : ∑ a, averagedRows M u a * f a =
      uniformWeight F * ∑ r, ∑ a, M.emission (u,r) a * f a := by
    simp only [averagedRows,mul_assoc,Finset.sum_mul,← Finset.mul_sum]
    rw [Finset.sum_comm]
  have he : (∑ a, averagedRows M s a * f a) < ∑ a, averagedRows M t a * f a := by
    rw [expand,expand]
    exact mul_lt_mul_of_pos_left (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      (fun r _ => hf r)) uniformWeight_pos
  rw [h] at he
  exact lt_irrefl _ he

theorem reduced_exists (M : Model (S × F) A) (P : Matrix S S ℝ)
    (hP : productRows M P) :
    ∃ N : Model S A, N.transition = P ∧ N.emission = averagedRows M ∧ SameWordLaw M N := by
  obtain ⟨r⟩ := ‹Nonempty F›
  have hn (s t : S) : 0 ≤ P s t := by
    have h := M.transition_nonneg (s,r) (t,r)
    rw [hP s r t r] at h
    exact nonneg_of_mul_nonneg_left h uniformWeight_pos
  have hp (s : S) : ∑ t, P s t = 1 := by
    have h := M.transition_sum (s,r)
    rw [Fintype.sum_prod_type] at h
    simp only [hP s r,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
    convert h using 1
    apply Finset.sum_congr rfl
    intro t _
    rw [mul_left_comm,mul_comm (Fintype.card F : ℝ),uniformWeight_mul_card,mul_one]
  have hs : P.transpose = P := by
    ext s t
    have h : M.transition (t,r) (s,r) = M.transition (s,r) (t,r) :=
      congrFun (congrFun M.transition_symm (s,r)) (t,r)
    rw [hP t r s r,hP s r t r] at h
    exact mul_right_cancel₀ uniformWeight_pos.ne' h
  have he (s : S) (a : A) : 0 ≤ averagedRows M s a :=
    mul_nonneg uniformWeight_pos.le (Finset.sum_nonneg (fun _ _ => M.emission_nonneg _ _))
  have hu (s : S) : ∑ a, averagedRows M s a = 1 := by
    unfold averagedRows
    rw [← Finset.mul_sum,Finset.sum_comm]
    simp [M.emission_sum]
  let N := averagedModel M P hn hp hs he hu
  exact ⟨N,rfl,rfl,fresh_coordinate_lumping M N hP (fun _ _ => rfl)⟩

/-- `thm:lumping` The reduced kernel and averaged emissions classify the observable laws under the test hypothesis. -/
theorem quotient_law (ps qs : List ℝ)
    (M : Model (Bits ps.length × F) A) (N : Model (Bits qs.length × G) A)
    (hP : productRows M (switchingKernel ps)) (hQ : productRows N (switchingKernel qs))
    (hp : NoFairRates ps) (hq : NoFairRates qs) (hm : distinguishable M) (hn : distinguishable N)
    (n : ℕ) (hsize : 2^ps.length + 2^qs.length ≤ n+1) :
    (∀ w : List A, w.length = n → wordProbability M w = wordProbability N w) ↔
    ps.length = qs.length ∧ ∃ e : Bits ps.length ≃ Bits qs.length,
      (∀ i a, averagedRows M i a = averagedRows N (e i) a) ∧
      (∀ i j, switchingKernel ps i j = switchingKernel qs (e i) (e j)) := by
  obtain ⟨U,hU,he,hu⟩ := reduced_exists M _ hP
  obtain ⟨V,hV,hf,hv⟩ := reduced_exists N _ hQ
  have hlen : Fintype.card (Bits ps.length) + Fintype.card (Bits qs.length) ≤ n+1 := by
    simpa using hsize
  constructor
  · intro h
    have hUV := (block_law U V n hlen).mpr (fun w hw =>
      (hu w).symm.trans ((h w hw).trans (hv w)))
    have hu' : Separated U := by rw [Separated,he]; exact averaged_separated M hm
    have hv' : Separated V := by rw [Separated,hf]; exact averaged_separated N hn
    rw [← he,← hf]
    exact independent_switching_identifiable ps qs U V hU hV hp hq hu' hv' hUV
  · rintro ⟨_,e,h₁,h₂⟩ w _
    rw [hu w,hv w]
    exact law_transport U V e (by rwa [he,hf]) (by rwa [hU,hV]) w

end IndependentSwitching
