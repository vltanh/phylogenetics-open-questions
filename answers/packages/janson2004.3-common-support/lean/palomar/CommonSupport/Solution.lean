module

public import CommonSupport.Main

@[expose] public section


namespace CommonSupportChallenge
open CommonSupport
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]

theorem support_bridge (M : A → A → NNReal) (n : ℕ)
    (a : A) (t : Boundary A B n) :
    0 < boundaryProbability M n a t ↔ Supports (fun i j => 0 < M i j) n a t := by
  exact CommonSupport.probability_pos_iff M n a t

theorem exact_recursion (R : A → A → Prop) (n : ℕ) (p : A × Finset A) :
    p ∈ exclusions (B := B) R n ↔ Witness (B := B) R n p := by
  exact CommonSupport.mem_exclusions_iff R n p

theorem stationarity (R : A → A → Prop) :
    exclusions (B := B) R (heightBound (A := A) + 1) =
      exclusions (B := B) R (heightBound (A := A)) := by
  exact CommonSupport.stationary_at_bound R

theorem height_bound (A : Type) [Fintype A] [DecidableEq A] :
    heightBound (A := A) ≤ Fintype.card A * 2 ^ Fintype.card A := by
  exact CommonSupport.heightBound_le

theorem finite_channel_criterion (M : A → A → NNReal) :
    (∃ n, ∀ (a a' : A) (t : Boundary A B n),
      0 < boundaryProbability M n a t ↔ 0 < boundaryProbability M n a' t) ↔
    ∀ a a' : A, (a, {a'}) ∉ exclusions (B := B) (fun i j => 0 < M i j)
      (heightBound (A := A)) := by
  exact CommonSupport.finite_channel_criterion M

theorem matrix_obstruction (M : A → A → NNReal) :
    (¬ ∃ n, ∀ (a a' : A) (t : Boundary A B n),
      0 < boundaryProbability M n a t ↔ 0 < boundaryProbability M n a' t) ↔
    ∃ E : Finset (A × Finset A),
      BlockingFamily (B := B) (fun i j => 0 < M i j) E := by
  exact CommonSupport.matrix_obstruction M

theorem one_step [Nonempty B] (R : A → A → Prop) :
    CommonAt (B := B) R 1 ↔ ∀ a a' c : A, R a c ↔ R a' c := by
  exact CommonSupport.common_one_iff R

theorem branch_replication {C : Type} [Fintype C] (R : A → A → Prop) (f : C → B)
    (hf : Function.Surjective f) (n : ℕ) (h : CommonAt (B := C) R n) :
    CommonAt (B := B) R n := by
  exact CommonSupport.common_of_surjection R f hf n h

end CommonSupportChallenge
