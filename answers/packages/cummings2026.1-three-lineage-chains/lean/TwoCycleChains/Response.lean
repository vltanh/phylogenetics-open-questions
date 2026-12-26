module

public import TwoCycleChains.ResponseDefs
public import TwoCycleChains.Main

@[expose] public noncomputable section
namespace TwoCycleChains
open scoped BigOperators

lemma act_mul {n : ℕ} (P Q : Kernel n) (v : Fin n → ℝ) :
    act (mulK P Q) v = act P (act Q v) := by
  funext i
  simp only [act,mulK,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

private lemma lift4_profile (row : Fin 6 → ℝ) (a b q p : ℝ)
    (h : (∑ j, row j * profile q j) = 1/3+p) :
    act (lift4 row a b) (profile q) = profile p := by
  funext i
  fin_cases i
  · exact h
  all_goals norm_num [act,lift4,profile,middleWeight,Fin.sum_univ_succ]
  ring

theorem edge_response (x q : ℝ) :
    act (edge4 x) (profile q) = profile (x^6*q) := by
  apply lift4_profile
  norm_num [edgeRow4,profile,middleWeight,Fin.sum_univ_succ]
  ring

theorem cycle_response (g x y q : ℝ) :
    act (cycle4 g x y) (profile q) = profile (offset4 g x y + survive4 g x y*q) := by
  apply lift4_profile
  norm_num [edgeRow4,split31,split22,profile,middleWeight,Fin.sum_univ_succ,offset4,survive4]
  ring

lemma step_response (s : Segment) (q : ℝ) :
    act (step4 s) (profile q) = profile (read4 (signature s) q) := by
  cases s with
  | edge z => simp [step4,edge_response,read4,signature]
  | cycle g x y => exact cycle_response g x y q

theorem chain_response (ps : List Segment) (q : ℝ) :
    act (product4 ps) (profile q) = profile (read4 (summary ps) q) := by
  induction ps with
  | nil =>
    funext i
    simp [act,product4,read4,summary]
  | cons s ps ih =>
    rw [product4,act_mul,ih,step_response,summary]
    congr 1
    simp [read4,combine]
    ring

theorem chain_triple (ps : List Segment) :
    product3 ps = kernel3 (summary ps 0) (summary ps 1) := by
  induction ps with
  | nil => rfl
  | cons s ps ih =>
    rw [product3,ih,summary]
    cases s <;> simp [step3,edge3,cycle_reduction,kernel_multiplication,signature,combine]

theorem summary_append (ps qs : List Segment) :
    summary (ps ++ qs) = combine (summary ps) (summary qs) := by
  induction ps with
  | nil => funext i; fin_cases i <;> simp [summary,combine]
  | cons s ps ih =>
    rw [List.cons_append,summary,ih,summary]
    funext i
    fin_cases i <;> simp [combine]
    all_goals ring

theorem summary_iff (ps qs : List Segment) :
    Equivalent ps qs ↔ summary ps = summary qs := by
  simp only [Equivalent,chain_triple,kernel_coordinates,chain_response]
  constructor
  · rintro ⟨⟨ha,hb⟩,h⟩
    have h0 := congrFun (h 0) 0
    have h1 := congrFun (h 1) 0
    simp only [profile,ite_true,read4] at h0 h1
    funext i
    fin_cases i
    · exact ha
    · exact hb
    · change summary ps 2 = summary qs 2
      linarith
    change summary ps 3 = summary qs 3
    linarith
  intro h
  simp only [h,and_self,implies_true]

end TwoCycleChains
