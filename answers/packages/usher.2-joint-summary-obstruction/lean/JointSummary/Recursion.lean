import JointSummary.Projection
open scoped Classical

namespace JointSummary
open scoped BigOperators

theorem join_sankoff (u v : Value) (p : Bool) :
    edgeCost (join u v) p =
      min (edgeCost u false + edgeCost v false + change false p)
          (edgeCost u true + edgeCost v true + change true p) := by
  rcases u with ⟨us, uc⟩
  rcases v with ⟨vs, vc⟩
  cases us <;> cases vs <;> cases p <;>
    simp [edgeCost, join, contains, change] <;> omega

theorem fitch_eq_sankoff (t : Tree) (p : Bool) :
    edgeCost (evaluate t) p = sankoff t p := by
  induction t generalizing p with
  | leaf b => cases b <;> cases p <;>
      simp [evaluate, leafValue, edgeCost, contains, sankoff, change]
  | fork t u iht ihu =>
      simpa only [evaluate, sankoff, join_sankoff, iht, ihu]

theorem rootScore_eq_sankoff (t : Tree) : rootScore t = sankoff t false :=
  fitch_eq_sankoff t false

theorem fitch_minimum (t : Tree) :
    (evaluate t).cost = min (sankoff t false) (sankoff t true) := by
  rw [← fitch_eq_sankoff t false, ← fitch_eq_sankoff t true]
  cases h : (evaluate t).state <;>
    simp [edgeCost, contains, h] <;> omega

theorem reference_context_score (t : Tree) :
    (evaluate (referenceContext t)).cost = rootScore t := by
  cases h : (evaluate t).state <;>
    simp [referenceContext, evaluate, rootScore, edgeCost, contains,
      join, leafValue, h]

theorem rootScore_coordinate (t : Tree) :
    rootScore t = (evaluate t).cost + o (evaluate t) := by
  cases h : (evaluate t).state <;> simp [rootScore, edgeCost, contains, o, h]

def headTailEquiv (n : ℕ) : Site (n + 1) ≃ Bool × Site n where
  toFun x := (x 0, Fin.tail x)
  invFun p := Fin.cons p.1 p.2
  left_inv x := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  right_inv p := by cases p; rfl

theorem sum_split {n : ℕ} (f : Site (n + 1) → ℤ) :
    (∑ x, f x) =
      (∑ x : Site n, f (Fin.cons false x)) +
      (∑ x : Site n, f (Fin.cons true x)) := by
  have h := Fintype.sum_equiv (headTailEquiv n) f
    (fun p => f (Fin.cons p.1 p.2)) (fun x => by
      congr 1
      ext i
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl)
  rw [h, Fintype.sum_prod_type, Fintype.sum_bool]
  exact add_comm _ _

theorem sign_cons {n : ℕ} (b : Bool) (x : Site n) :
    sign (Fin.cons b x) = bitSign b * sign x := by
  simp [sign, Fin.prod_univ_succ]

theorem signed_next_sum (base : Site 4 → Tree) (k : ℕ) (g : Value → ℤ) :
    (∑ x : Site (k + 1 + 4), sign x * g (evaluate (padded base (k + 1) x))) =
      ∑ x : Site (k + 4), sign x *
        (g (step false (evaluate (padded base k x))) -
         g (step true (evaluate (padded base k x)))) := by
  rw [sum_split, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  simp [padded, evaluate, step, sign_cons, bitSign, mul_sub] <;> ring

theorem plain_next_sum (base : Site 4 → Tree) (k : ℕ) (g : Value → ℤ) :
    (∑ x : Site (k + 1 + 4), g (evaluate (padded base (k + 1) x))) =
      ∑ x : Site (k + 4),
        (g (step false (evaluate (padded base k x))) +
         g (step true (evaluate (padded base k x)))) := by
  rw [sum_split, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  simp [padded, evaluate, step]

theorem signed_pointwise (v : Value) :
    z (step false v) - z (step true v) = z v + a v ∧
    o (step false v) - o (step true v) = -o v - a v ∧
    a (step false v) - a (step true v) = o v - z v ∧
    (step false v).cost - (step true v).cost = o v - z v := by
  rcases v with ⟨s, c⟩
  cases s <;> simp [step, join, leafValue, z, o, a] <;> omega

theorem plain_pointwise (v : Value) :
    z (step false v) + z (step true v) = z v + a v ∧
    o (step false v) + o (step true v) = o v + a v ∧
    a (step false v) + a (step true v) = z v + o v ∧
    (step false v).cost + (step true v).cost = 2 * v.cost + z v + o v := by
  rcases v with ⟨s, c⟩
  cases s <;> simp [step, join, leafValue, z, o, a] <;> omega

theorem signedStats_succ (base : Site 4 → Tree) (k : ℕ) :
    signedStats base (k + 1) = signedStep (signedStats base k) := by
  apply Stats.ext
  · change (∑ x, sign x * z (evaluate (padded base (k + 1) x))) = _
    rw [signed_next_sum]
    simp_rw [(signed_pointwise _).1, mul_add]
    simp [signedStep, signedStats, statistics, Finset.sum_add_distrib]
  · change (∑ x, sign x * o (evaluate (padded base (k + 1) x))) = _
    rw [signed_next_sum]
    simp_rw [(signed_pointwise _).2.1, mul_sub, mul_neg]
    simp [signedStep, signedStats, statistics, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib]
  · change (∑ x, sign x * a (evaluate (padded base (k + 1) x))) = _
    rw [signed_next_sum]
    simp_rw [(signed_pointwise _).2.2.1, mul_sub]
    simp [signedStep, signedStats, statistics, Finset.sum_sub_distrib]
  · change (∑ x, sign x * (evaluate (padded base (k + 1) x)).cost) = _
    rw [signed_next_sum]
    simp_rw [(signed_pointwise _).2.2.2, mul_sub]
    simp [signedStep, signedStats, statistics, Finset.sum_sub_distrib]

theorem plainStats_succ (base : Site 4 → Tree) (k : ℕ) :
    plainStats base (k + 1) = plainStep (plainStats base k) := by
  apply Stats.ext
  · change (∑ x, 1 * z (evaluate (padded base (k + 1) x))) = _
    simp only [one_mul]
    rw [plain_next_sum]
    simp_rw [(plain_pointwise _).1]
    simp [plainStep, plainStats, statistics, Finset.sum_add_distrib]
  · change (∑ x, 1 * o (evaluate (padded base (k + 1) x))) = _
    simp only [one_mul]
    rw [plain_next_sum]
    simp_rw [(plain_pointwise _).2.1]
    simp [plainStep, plainStats, statistics, Finset.sum_add_distrib]
  · change (∑ x, 1 * a (evaluate (padded base (k + 1) x))) = _
    simp only [one_mul]
    rw [plain_next_sum]
    simp_rw [(plain_pointwise _).2.2.1]
    simp [plainStep, plainStats, statistics, Finset.sum_add_distrib]
  · change (∑ x, 1 * (evaluate (padded base (k + 1) x)).cost) = _
    simp only [one_mul]
    rw [plain_next_sum]
    simp_rw [(plain_pointwise _).2.2.2]
    simp [plainStep, plainStats, statistics, Finset.sum_add_distrib,
      Finset.mul_sum]

theorem score_sums (base : Site 4 → Tree) (k : ℕ) :
    (∑ x : Site (k + 4), rootScore (padded base k x)) =
      (plainStats base k).cost + (plainStats base k).one ∧
    signedSum (fun x => rootScore (padded base k x)) =
      (signedStats base k).cost + (signedStats base k).one := by
  constructor <;>
    simp [rootScore_coordinate, signedSum, signedStats, plainStats, statistics,
      mul_add, Finset.sum_add_distrib]

end JointSummary
