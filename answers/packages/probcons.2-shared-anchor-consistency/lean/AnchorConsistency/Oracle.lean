import AnchorConsistency.Posterior
import AnchorConsistency.Kernel

noncomputable section
open scoped BigOperators Matrix
namespace AnchorConsistency

/-- A matched one-letter pair and an unmatched one-letter pair are both valid
monotone matching states. The unmatched state represents a gap-only path. -/
def oneLetterMatching (matched : Bool) : PairAlignment 1 1 where
  matchedPairs := if matched then {(0,0)} else ∅
  row_unique := by intro i j j' h h'; exact Subsingleton.elim _ _
  col_unique := by intro i i' j h h'; exact Subsingleton.elim _ _
  increasing := by
    intro i i' j j' h h' hlt
    have heq : i = i' := Subsingleton.elim _ _
    exact False.elim ((ne_of_lt hlt) heq)

def oneLetterPosterior (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) : PairPosterior 1 1 Bool where
  alignment := oneLetterMatching
  probability := fun b => if b then p else 1-p
  nonneg := by
    intro b
    cases b
    · change 0 ≤ 1-p
      linarith [hp.2]
    · exact hp.1
  total := by
    rw [Fintype.sum_bool]
    change p + (1-p) = 1
    ring

theorem one_letter_realization (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    matchMarginal (oneLetterPosterior p hp) 0 0 = p := by
  simp [matchMarginal, oneLetterPosterior, oneLetterMatching, Fintype.sum_bool]

variable {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]

/-- A symmetric single off-diagonal pair in a one-letter-per-sequence family. -/
def edgeKernel (u v : S) (t : ℝ) : Matrix S S ℝ := fun a b =>
  if a = b then 1 else if (a = u ∧ b = v) ∨ (a = v ∧ b = u) then t else 0

 theorem scalar_valid (P : Matrix S S ℝ)
    (hbound : ∀ a b, P a b ∈ Set.Icc (0 : ℝ) 1)
    (hsym : ∀ a b, P a b = P b a) (hdiag : ∀ a, P a a = 1) : ValidKernel id P := by
  refine ⟨fun a b => (hbound a b).1, hsym, ?_, ?_⟩
  · intro a b hab
    change a = b at hab
    subst b
    simp [hdiag]
  · intro a s
    simpa [fiberSum, fiberIndicator] using (hbound a s).2

 theorem edge_valid (u v : S) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ValidKernel id (edgeKernel u v t) := by
  apply scalar_valid
  · intro a b
    unfold edgeKernel
    split_ifs <;> simp_all
  · intro a b
    simp [edgeKernel, eq_comm, and_comm, or_comm]
  · intro a
    simp [edgeKernel]

 theorem edge_unobserved (u v : S) (t : ℝ) (a b : S)
    (h : ¬ ((a = u ∧ b = v) ∨ (a = v ∧ b = u))) :
    edgeKernel u v t a b = (1 : Matrix S S ℝ) a b := by
  simp [edgeKernel, h, Matrix.one_apply]

 theorem edge_consistency (u v : S) (huv : u ≠ v) (t : ℝ) :
    consistency id (edgeKernel u v t) u v = 2 * t / Fintype.card S := by
  rw [consistency_matrix]
  simp only [resetIdentity, id_eq, if_neg huv, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  have hterm (r : S) : edgeKernel u v t u r * edgeKernel u v t r v =
      (if r = u then t else 0) + (if r = v then t else 0) := by
    by_cases hru : r = u
    · subst r
      simp [edgeKernel, huv, Ne.symm huv]
    · by_cases hrv : r = v
      · subst r
        simp [edgeKernel, huv, Ne.symm huv]
      · simp [edgeKernel, huv, Ne.symm huv, hru, hrv, Ne.symm hru, Ne.symm hrv]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [div_eq_mul_inv]
  ring

/-- These two valid source families agree on every queried unordered pair except
{u,v}, but their full first-round answer at (u,v) differs. Therefore an exact
black-box algorithm must query every pair in the worst case. This is an oracle
model of arbitrary finite alignment posteriors, not one fixed biological HMM. -/
theorem exact_oracle_obstruction (queries : Finset (S × S)) (u v : S) (huv : u ≠ v)
    (hmiss : ∀ ab ∈ queries, ¬ ((ab.1 = u ∧ ab.2 = v) ∨ (ab.1 = v ∧ ab.2 = u))) :
    (∀ ab ∈ queries, edgeKernel u v 0 ab.1 ab.2 = edgeKernel u v 1 ab.1 ab.2) ∧
      consistency id (edgeKernel u v 0) u v ≠ consistency id (edgeKernel u v 1) u v := by
  constructor
  · intro ab hab
    rw [edge_unobserved u v 0 ab.1 ab.2 (hmiss ab hab),
      edge_unobserved u v 1 ab.1 ab.2 (hmiss ab hab)]
  · rw [edge_consistency u v huv 0, edge_consistency u v huv 1]
    have hc := count_pos S
    have hpos : (0 : ℝ) < 2 / (Fintype.card S : ℝ) := div_pos (by norm_num) hc
    simpa using ne_of_lt hpos

/-- A clique on unqueried one-letter sequences; all other entries form identity. -/
def cliqueKernel (B : Finset S) : Matrix S S ℝ := fun a b =>
  if a = b ∨ (a ∈ B ∧ b ∈ B) then 1 else 0

 theorem clique_valid (B : Finset S) : ValidKernel id (cliqueKernel B) := by
  apply scalar_valid
  · intro a b; unfold cliqueKernel; split_ifs <;> norm_num
  · intro a b; simp [cliqueKernel, eq_comm, and_comm]
  · intro a; simp [cliqueKernel]

 theorem clique_unobserved (B : Finset S) (a b : S) (h : ¬ (a ∈ B ∧ b ∈ B)) :
    cliqueKernel B a b = (1 : Matrix S S ℝ) a b := by
  simp [cliqueKernel, h, Matrix.one_apply]

 theorem clique_consistency (B : Finset S) (u v : S) (hu : u ∈ B) (hv : v ∈ B) (huv : u ≠ v) :
    consistency id (cliqueKernel B) u v = (B.card : ℝ) / Fintype.card S := by
  rw [consistency_matrix]
  simp only [resetIdentity, id_eq, if_neg huv, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  have hterm (r : S) : cliqueKernel B u r * cliqueKernel B r v =
      if r ∈ B then (1 : ℝ) else 0 := by
    by_cases hr : r ∈ B
    · simp [cliqueKernel, hu, hv, hr]
    · have hru : r ≠ u := by
        intro h
        apply hr
        simpa [h] using hu
      have hrv : r ≠ v := by
        intro h
        apply hr
        simpa [h] using hv
      simp [cliqueKernel, hu, hv, hr, hru, hrv, Ne.symm hru, Ne.symm hrv]
  simp_rw [hterm]
  have hsum : (∑ r : S, if r ∈ B then (1 : ℝ) else 0) = B.card := by simp
  rw [hsum, div_eq_mul_inv, mul_comm]

/-- Any common answer for two indistinguishable completions must incur at least
half their separation on one completion. -/
theorem indistinguishable_error (q d : ℝ) (hd : 0 ≤ d) :
    d / 2 ≤ |q| ∨ d / 2 ≤ |q-d| := by
  by_contra h
  push_neg at h
  have htriangle : |d| ≤ |q| + |q-d| := by
    calc
      |d| = |q - (q-d)| := by congr 1; ring
      _ ≤ |q| + |q-d| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le q (-(q-d))
  rw [abs_of_nonneg hd] at htriangle
  linarith

end AnchorConsistency
