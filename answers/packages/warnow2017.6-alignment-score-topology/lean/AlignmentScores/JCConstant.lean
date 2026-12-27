module
public import AlignmentScores.JCDefs

@[expose] public noncomputable section
namespace AlignmentScoresProof.JC
open AlignmentScores Finset

variable {n : ℕ} {u v : JCParameterTree n} {p q : ℝ} {A B : Fin 4 → ℝ}

lemma transition_sum (p : ℝ) (b : Fin 4) : ∑ a, jcTransition p a b = 1 := by
  have eq (a : Fin 4) : jcTransition p a b = (if a = b then 1 - 4*p else 0) + p := by
    unfold jcTransition
    split <;> ring
  simp [eq,sum_add_distrib]

lemma transition_nn (hp : p ∈ Set.Icc 0 (1/4 : ℝ)) (a b : Fin 4) :
    0 ≤ jcTransition p a b := by
  unfold jcTransition
  split
  · linarith [hp.2]
  exact hp.1

lemma transition_bound (hp : p ∈ Set.Icc 0 (1/4 : ℝ)) (a b : Fin 4) :
    jcTransition p a b ≤ 1 - 3*p := by
  unfold jcTransition
  split
  · exact le_rfl
  linarith [hp.2]

lemma branch_sum (p : ℝ) (A : Fin 4 → ℝ) : ∑ a, branch p A a = ∑ a, A a := by
  unfold branch
  rw [sum_comm]
  simp [← sum_mul,transition_sum]

lemma branch_nn (hp : p ∈ Set.Icc 0 (1/4 : ℝ)) (hA : ∀ a, 0 ≤ A a) (a : Fin 4) :
    0 ≤ branch p A a :=
  sum_nonneg fun b _ => mul_nonneg (transition_nn hp _ b) (hA b)

lemma partial_nn (hu : u.valid) (f : Column n 4) (a : Fin 4) : 0 ≤ jcPartial f u a := by
  induction u generalizing a with
  | leaf i => simp [jcPartial]; split <;> norm_num
  | fork l pl r pr ihl ihr =>
    exact mul_nonneg (branch_nn hu.1 (ihl hu.2.2.1) a) (branch_nn hu.2.1 (ihr hu.2.2.2) a)

lemma site_nn (hu : u.valid) (f : Column n 4) : 0 ≤ site u f :=
  div_nonneg (sum_nonneg fun _ _ => partial_nn hu _ _) (by norm_num)

lemma mass_nn (x : Fin 4) (hu : u.valid) : 0 ≤ mass x u :=
  sum_nonneg fun _ _ => partial_nn hu _ _

lemma branches_le (hp : p ∈ Set.Icc 0 (1/4 : ℝ)) (hq : q ∈ Set.Icc 0 (1/4 : ℝ))
    (hA : ∀ a, 0 ≤ A a) (hB : ∀ b, 0 ≤ B b) :
    (∑ a, branch p A a * branch q B a) ≤ (1-3*p) * (∑ a, A a) * (∑ b, B b) := by
  rw [← branch_sum q B,mul_sum]
  apply sum_le_sum
  intro a _
  apply mul_le_mul_of_nonneg_right _ (branch_nn hq hB _)
  rw [mul_sum]
  exact sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (transition_bound hp _ _) (hA b)

lemma mass_le (x : Fin 4) (hu : u.valid) : mass x u ≤ 1 := by
  induction u with
  | leaf i => simp [mass,jcPartial]
  | fork l pl r pr ihl ihr =>
    apply (branches_le hu.1 hu.2.1
      (partial_nn hu.2.2.1 (fun _ => some x)) (partial_nn hu.2.2.2 (fun _ => some x))).trans
    have ht : 1 - 3*pl ≤ 1 := by linarith [hu.1.1]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht (mass_nn x hu.2.2.1))
      (mass_nn x hu.2.2.2)).trans (by
        rw [one_mul]
        exact (mul_le_mul_of_nonneg_right (ihl hu.2.2.1) (mass_nn x hu.2.2.2)).trans
          (by rw [one_mul]; exact ihr hu.2.2.2))

lemma mass_controls (x : Fin 4) (h : (JCParameterTree.fork u p v q).valid) :
    mass x (.fork u p v q) ≤ mass x u ∧ mass x (.fork u p v q) ≤ mass x v ∧
    p ≤ 1 - mass x (.fork u p v q) ∧ q ≤ 1 - mass x (.fork u p v q) := by
  have hl := mass_nn x h.2.2.1
  have hr := mass_nn x h.2.2.2
  have hle := mass_le x h.2.2.1
  have hre := mass_le x h.2.2.2
  have hb : mass x (.fork u p v q) ≤ (1-3*p)*mass x u*mass x v :=
    branches_le h.1 h.2.1 (partial_nn h.2.2.1 _) (partial_nn h.2.2.2 _)
  have hc : mass x (.fork u p v q) ≤ (1-3*q)*mass x v*mass x u := by
    change (∑ a, branch p (jcPartial (fun _ => some x) u) a *
      branch q (jcPartial (fun _ => some x) v) a) ≤ _
    simp_rw [mul_comm (branch p _ _)]
    exact branches_le h.2.1 h.1 (partial_nn h.2.2.2 _) (partial_nn h.2.2.1 _)
  have hprod : mass x (.fork u p v q) ≤ mass x u * mass x v := by
    rw [mul_assoc] at hb
    exact hb.trans (mul_le_of_le_one_left (mul_nonneg hl hr) (by linarith [h.1.1]))
  have hprod' : mass x u * mass x v ≤ 1 := (mul_le_of_le_one_right hl hre).trans hle
  refine ⟨hprod.trans (mul_le_of_le_one_right hl hre),
    hprod.trans (mul_le_of_le_one_left hr hle),?_,?_⟩
  · rw [mul_assoc] at hb
    have hi := hb.trans (mul_le_of_le_one_right (by linarith [h.1.2]) hprod')
    linarith [h.1.1]
  · rw [mul_assoc,mul_comm (mass x v)] at hc
    have hi := hc.trans (mul_le_of_le_one_right (by linarith [h.2.1.2]) hprod')
    linarith [h.2.1.1]

end AlignmentScoresProof.JC
