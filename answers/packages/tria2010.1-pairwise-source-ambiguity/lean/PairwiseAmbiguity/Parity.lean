module

public import PairwiseAmbiguity.Channels
public import PairwiseAmbiguity.Mimic

set_option autoImplicit false

@[expose] public section

noncomputable section
namespace PairwiseAmbiguity
open Finset
open scoped Classical

private theorem channel_sign (s : ℝ) (x y : Bool) :
    channel s x y = (1 + s * signOf x * signOf y)/2 := by
  cases x <;> cases y <;> norm_num [channel,signOf] <;> ring

set_option maxHeartbeats 1300000 in
/-- `lem:binary` Expand the binary law in pair signs and the fourth coefficient. -/
theorem binary_formula (s : Split) (a : Fin 4 → ℝ) (b : ℝ) :
    cfn s a b = expansion (fidelity s a b) (fourth a) := by
  funext x
  cases s <;>
    norm_num [cfn, expansion, parity, Fin.prod_univ_four, pairLaw, channel_sign, fourth,
      fidelity,leftTaxon,rightTaxon,leftSide,show signOf true = 1 by rfl,
      show signOf false = -1 by rfl] <;> ring

private theorem sign_flip (x : Bool) : signOf (!x) = -signOf x := by
  cases x <;> simp [signOf]

private def flip (k : Fin 4) (x : Pattern) : Pattern := fun i => if i = k then !(x i) else x i

private theorem flipped (k : Fin 4) (x : Pattern) : parity (flip k x) = -parity x := by
  fin_cases k <;> norm_num [parity,Fin.prod_univ_four,flip,sign_flip]

private theorem flip_twice (k : Fin 4) (x : Pattern) : flip k (flip k x) = x := by
  funext i
  by_cases h : i = k <;> simp [flip,h]

/-- `lem:marginal` An observable omitting one leaf is orthogonal to parity. -/
theorem parity_cancels (t : Pattern → ℝ) (k : Fin 4) (ht : omits t k) :
    ∑ x, t x * parity x = 0 := by
  let e : Pattern ≃ Pattern := ⟨flip k,flip k,flip_twice k,flip_twice k⟩
  have h := e.sum_comp (fun x => t x * parity x)
  have eq (x : Pattern) : t (e x) * parity (e x) = -(t x * parity x) := by
    change t (flip k x) * parity (flip k x) = _
    rw [flipped,ht _ x (fun i hi => by simp [flip,hi]),mul_neg]
  simp_rw [eq,sum_neg_distrib] at h
  linarith

/-- `lem:marginal` The joint law on any proper subset depends only on pairs. -/
theorem lower_marginals (r : PairVector) (h h' : ℝ) (t : Pattern → ℝ)
    (k : Fin 4) (ht : omits t k) :
    ∑ x, t x * expansion r h x = ∑ x, t x * expansion r h' x := by
  have diff (x : Pattern) : t x * expansion r h x - t x * expansion r h' x =
      (t x * parity x) * ((h - h')/16) := by unfold expansion; ring
  rw [← sub_eq_zero,← sum_sub_distrib]
  simp_rw [diff,← sum_mul,parity_cancels t k ht,zero_mul]

/-- `lem:marginal` The parity expectation difference is the coefficient difference. -/
theorem parity_gap (r : PairVector) (h h' : ℝ) :
    (∑ x, parity x * expansion r h x) - (∑ x, parity x * expansion r h' x) = h - h' := by
  have sqs (x : Bool) : signOf x ^ 2 = 1 := by cases x <;> norm_num [signOf]
  have sq (x : Pattern) : parity x ^ 2 = 1 := by simp [parity,← prod_pow,sqs]
  have diff (x : Pattern) : parity x * expansion r h x - parity x * expansion r h' x =
      (h - h')/16 := by
    unfold expansion
    linear_combination (h - h')/16 * sq x
  rw [← sum_sub_distrib]
  simp_rw [diff]
  norm_num [Pattern,Site,Fintype.card_fun]
  ring

private theorem available (i j : Fin 4) : ∃ k : Fin 4, i ≠ k ∧ j ≠ k := by
  have h : ({i,j} : Finset (Fin 4)).card < (univ : Finset (Fin 4)).card := by
    rw [card_univ,Fintype.card_fin]
    have hle := card_insert_le i ({j} : Finset (Fin 4))
    rw [card_singleton] at hle
    omega
  obtain ⟨k,_,hk⟩ := exists_mem_notMem_of_card_lt_card h
  simp at hk
  exact ⟨k,Ne.symm hk.1,Ne.symm hk.2⟩

/-- `lem:marginal` The parity expectation equals the fourth coefficient. -/
theorem parity_mean (r : PairVector) (h : ℝ) : ∑ x, parity x * expansion r h x = h := by
  have zero (i j : Fin 4) (u : ℝ) :
      ∑ x, parity x * (u * signOf (x i) * signOf (x j)) = 0 := by
    obtain ⟨k,hi,hj⟩ := available i j
    simp_rw [mul_comm (parity _)]
    exact parity_cancels _ k (fun x y e => by rw [e i hi,e j hj])
  have hp : ∑ x, parity x = 0 := by
    simpa using parity_cancels (fun _ => 1) 0 (by intro x y e; rfl)
  have hzero : ∑ x, parity x * expansion r 0 x = 0 := by
    simp only [expansion,zero_mul,add_zero,mul_div_assoc',mul_add,mul_one,
      ← sum_div,sum_add_distrib,zero,hp,zero_div]
  linarith [parity_gap r h 0]

/-- `lem:marginal` The pair mismatch means agree. -/
theorem pair_means (r : PairVector) (h h' : ℝ) (i j : Fin 4) :
    means (expansion r h) i j = means (expansion r h') i j := by
  obtain ⟨k,hi,hj⟩ := available i j
  let t (x : Pattern) : ℝ := if x i = x j then 0 else 1
  have ht : omits t k := by
    intro x y e
    unfold t
    rw [e i hi,e j hj]
  simpa [t,ite_mul,means] using lower_marginals r h h' t k ht

end PairwiseAmbiguity
