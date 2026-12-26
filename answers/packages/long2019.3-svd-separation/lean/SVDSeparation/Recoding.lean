import SVDSeparation.Main

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

namespace SVDSeparation
open scoped BigOperators

lemma flip_sign (i : State) : sign (flip i) = -sign i := by
  fin_cases i <;> norm_num [flip, sign, Equiv.swap_apply_def]

lemma recode_flat0 (e : Equiv.Perm State) (p : Tensor) :
    flat0 (recode e p) = (flat0 p).submatrix (liftFirst e) (Equiv.refl Pair) := rfl

lemma recode_flat1 (e : Equiv.Perm State) (p : Tensor) :
    flat1 (recode e p) = (flat1 p).submatrix (liftFirst e) (Equiv.refl Pair) := rfl

lemma recode_flat2 (e : Equiv.Perm State) (p : Tensor) :
    flat2 (recode e p) = (flat2 p).submatrix (liftFirst e) (Equiv.refl Pair) := rfl

theorem recode_ranks (e : Equiv.Perm State) (p : Tensor) :
    (flat0 (recode e p)).rank = (flat0 p).rank ∧
    (flat1 (recode e p)).rank = (flat1 p).rank ∧
    (flat2 (recode e p)).rank = (flat2 p).rank := by
  refine ⟨?_, ?_, ?_⟩
  · rw [recode_flat0]
    exact Matrix.rank_submatrix (flat0 p) (liftFirst e) (Equiv.refl Pair)
  · rw [recode_flat1]
    exact Matrix.rank_submatrix (flat1 p) (liftFirst e) (Equiv.refl Pair)
  · rw [recode_flat2]
    exact Matrix.rank_submatrix (flat2 p) (liftFirst e) (Equiv.refl Pair)

lemma frobSq_submatrix {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) (e : Equiv.Perm m) (f : Equiv.Perm n) :
    frobSq (A.submatrix e f) (B.submatrix e f) = frobSq A B := by
  change (∑ i, ∑ j, (A (e i) (f j) - B (e i) (f j))^2) =
    ∑ i, ∑ j, (A i j - B i j)^2
  calc
    _ = ∑ i, ∑ j, (A i (f j) - B i (f j))^2 :=
      Equiv.sum_comp e (fun i : m => ∑ j : n, (A i (f j) - B i (f j))^2)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      exact Equiv.sum_comp f (fun j : n => (A i j - B i j)^2)

theorem rankDistances_submatrix {m n : Type*} [Fintype m] [Fintype n]
    (r : ℕ) (A : Matrix m n ℝ) (e : Equiv.Perm m) (f : Equiv.Perm n) :
    rankDistances r (A.submatrix e f) = rankDistances r A := by
  ext d
  constructor
  · rintro ⟨B,hB,he⟩
    refine ⟨B.submatrix e.symm f.symm, by simpa using hB, ?_⟩
    have hh := frobSq_submatrix (A.submatrix e f) B e.symm f.symm
    have haa : (A.submatrix e f).submatrix e.symm f.symm = A := by ext i j; simp
    rw [haa] at hh
    exact hh.trans he
  · rintro ⟨B,hB,he⟩
    refine ⟨B.submatrix e f, by simpa using hB, ?_⟩
    exact (frobSq_submatrix A B e f).trans he

/-- This is stronger than preserving one SVD score: all attainable distances at every rank. -/
theorem recode_rankDistances (e : Equiv.Perm State) (p : Tensor) (r : ℕ) :
    rankDistances r (flat0 (recode e p)) = rankDistances r (flat0 p) ∧
    rankDistances r (flat1 (recode e p)) = rankDistances r (flat1 p) ∧
    rankDistances r (flat2 (recode e p)) = rankDistances r (flat2 p) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [recode_flat0]
    exact rankDistances_submatrix r (flat0 p) (liftFirst e) (Equiv.refl Pair)
  · rw [recode_flat1]
    exact rankDistances_submatrix r (flat1 p) (liftFirst e) (Equiv.refl Pair)
  · rw [recode_flat2]
    exact rankDistances_submatrix r (flat2 p) (liftFirst e) (Equiv.refl Pair)

theorem recode_probability (e : Equiv.Perm State) {p : Tensor} (hp : Probability p) :
    Probability (recode e p) := by
  constructor
  · intro x; exact hp.1 _
  · change (∑ x, p (liftPattern e x)) = 1
    rw [Equiv.sum_comp (liftPattern e) p]
    exact hp.2

theorem recode_fullSupport (e : Equiv.Perm State) {p : Tensor} (hp : FullSupport p) :
    FullSupport (recode e p) := fun x => hp _

theorem flip_contrast (p : Tensor) : contrast (recode flip p) = -contrast p := by
  calc
    contrast (recode flip p) = ∑ x, -(weight (liftPattern flip x) * p (liftPattern flip x)) := by
      apply Finset.sum_congr rfl
      intro x _
      rcases x with ⟨i,j,k,l⟩
      change sign i * sign j * p (flip i,j,k,l) =
        -(sign (flip i) * sign j * p (flip i,j,k,l))
      rw [flip_sign]
      ring
    _ = ∑ x, -(weight x * p x) :=
      Equiv.sum_comp (liftPattern flip) (fun x : Pattern => -(weight x * p x))
    _ = -contrast p := by simp [contrast]

theorem spectral_collision_distance (p q : Tensor) (hq : nonnegativeContrast q) :
    contrast p / 2 ≤ tv (recode flip p) q :=
  negative_contrast_distance (flip_contrast p) hq

/-- Recoding observations commutes exactly with forming empirical site-pattern frequencies. -/
theorem empirical_recode (e : Equiv.Perm State) {n : ℕ} (data : Fin n → Pattern) :
    empirical (fun t => liftPattern e.symm (data t)) = recode e (empirical data) := by
  ext x
  unfold empirical recode
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  have he : liftPattern e.symm (data t) = x ↔ data t = liftPattern e x := by
    change (liftPattern e).symm (data t) = x ↔ data t = liftPattern e x
    exact (Equiv.symm_apply_eq (liftPattern e))
  change (if liftPattern e.symm (data t) = x then (1:ℝ) else 0) =
    (if data t = liftPattern e x then (1:ℝ) else 0)
  simp only [he]

/-- The entire rank-distance summary agrees for every finite data set, not just in expectation. -/
theorem empirical_spectral_collision (e : Equiv.Perm State) {n : ℕ}
    (data : Fin n → Pattern) (r : ℕ) :
    rankDistances r (flat0 (empirical (fun t => liftPattern e.symm (data t)))) =
      rankDistances r (flat0 (empirical data)) ∧
    rankDistances r (flat1 (empirical (fun t => liftPattern e.symm (data t)))) =
      rankDistances r (flat1 (empirical data)) ∧
    rankDistances r (flat2 (empirical (fun t => liftPattern e.symm (data t)))) =
      rankDistances r (flat2 (empirical data)) := by
  rw [empirical_recode]
  exact recode_rankDistances e (empirical data) r

theorem empirical_procedure_invariant {O : Type*}
    (procedure : (ℕ → Set ℝ × Set ℝ × Set ℝ) → O)
    (e : Equiv.Perm State) {n : ℕ} (data : Fin n → Pattern) :
    procedure (spectralSummary (empirical (fun t => liftPattern e.symm (data t)))) =
      procedure (spectralSummary (empirical data)) := by
  congr 1
  funext r
  obtain ⟨h0,h1,h2⟩ := empirical_spectral_collision e data r
  simp only [spectralSummary, h0, h1, h2]

end SVDSeparation
