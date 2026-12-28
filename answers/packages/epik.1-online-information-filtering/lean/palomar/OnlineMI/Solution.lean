import Mathlib
set_option autoImplicit false
open scoped NNRat
namespace OnlineMIChallenge


abbrev Weight := ℚ≥0
abbrev Word (sigma : ℕ) := List (Fin sigma)

/-- One component is one (ghost, window) pair.  The source's sliding-window
    and both-ghost maximum is represented by `Fin components`. -/
abbrev Profiles (components sigma : ℕ) := Fin components → ℕ → Fin sigma → Weight

def wordProbability {C sigma : ℕ} (P : Profiles C sigma)
    (c : Fin C) : ℕ → Word sigma → Weight
  | _, [] => 1
  | j, a :: w => P c j a * wordProbability P c (j+1) w

def suffixProduct {C : ℕ} (bound : Fin C → ℕ → Weight)
    (c : Fin C) : ℕ → ℕ → Weight
  | _, 0 => 1
  | j, h+1 => bound c j * suffixProduct bound c (j+1) h

def lowerAt {C sigma : ℕ} (P : Profiles C sigma)
    (lo : Fin C → ℕ → Weight) (j : ℕ) (stem : Word sigma)
    (h : ℕ) (c : Fin C) : Weight :=
  wordProbability P c j stem * suffixProduct lo c (j+stem.length) h

def upperAt {C sigma : ℕ} (P : Profiles C sigma)
    (hi : Fin C → ℕ → Weight) (j : ℕ) (stem : Word sigma)
    (h : ℕ) (c : Fin C) : Weight :=
  wordProbability P c j stem * suffixProduct hi c (j+stem.length) h

def branchScore {C sigma : ℕ} (P : Profiles C sigma)
    (j : ℕ) (w : Word sigma) : Weight :=
  (Finset.univ : Finset (Fin C)).sup (fun c => wordProbability P c j w)

def branchLower {C sigma : ℕ} (P : Profiles C sigma)
    (lo : Fin C → ℕ → Weight) (j : ℕ) (p : Word sigma) (h : ℕ) : Weight :=
  (Finset.univ : Finset (Fin C)).sup (lowerAt P lo j p h)

def branchUpper {C sigma : ℕ} (P : Profiles C sigma)
    (hi : Fin C → ℕ → Weight) (j : ℕ) (p : Word sigma) (h : ℕ) : Weight :=
  (Finset.univ : Finset (Fin C)).sup (upperAt P hi j p h)

def filled (eps value : Weight) : Weight := max eps value

def active {C sigma : ℕ} (P : Profiles C sigma)
    (j : ℕ) (eps : Weight) (w : Word sigma) : Prop :=
  eps < branchScore P j w

/-- The logarithmic mutual-information functional is stated in the paper.
    Formalized search results below are parameterized by a proved upper
    envelope, rather than silently postulating a theorem about `Real.log`. -/
structure BoundCertificate (branches : ℕ) where
  information : (Fin branches → Weight) → ℝ
  envelope : (Fin branches → Weight) → (Fin branches → Weight) → ℝ
  sound : ∀ l u s, (∀ b, l b ≤ s b ∧ s b ≤ u b) →
    information s ≤ envelope l u

theorem wordProbability_append {C sigma : ℕ} (P : Profiles C sigma)
    (c : Fin C) (j : ℕ) (p v : Word sigma) :
    wordProbability P c j (p ++ v) =
      wordProbability P c j p * wordProbability P c (j+p.length) v := by
  induction p generalizing j with
  | nil => simp [wordProbability]
  | cons a p ih =>
      simp [wordProbability, ih, mul_assoc, Nat.add_assoc, Nat.add_comm 1]

theorem suffixProduct_length_zero {C : ℕ} (b : Fin C → ℕ → Weight)
    (c : Fin C) (j : ℕ) : suffixProduct b c j 0 = 1 := rfl

theorem probability_lower {C sigma : ℕ} (P : Profiles C sigma)
    (lo : Fin C → ℕ → Weight)
    (hlo : ∀ c j a, lo c j ≤ P c j a)
    (c : Fin C) (j : ℕ) (w : Word sigma) :
    suffixProduct lo c j w.length ≤ wordProbability P c j w := by
  induction w generalizing j with
  | nil => simp [wordProbability,suffixProduct]
  | cons a w ih =>
      simp only [List.length_cons,wordProbability,suffixProduct]
      exact mul_le_mul (hlo c j a) (ih (j+1)) (by positivity) (by positivity)

theorem probability_upper {C sigma : ℕ} (P : Profiles C sigma)
    (hi : Fin C → ℕ → Weight)
    (hhi : ∀ c j a, P c j a ≤ hi c j)
    (c : Fin C) (j : ℕ) (w : Word sigma) :
    wordProbability P c j w ≤ suffixProduct hi c j w.length := by
  induction w generalizing j with
  | nil => simp [wordProbability,suffixProduct]
  | cons a w ih =>
      simp only [List.length_cons,wordProbability,suffixProduct]
      exact mul_le_mul (hhi c j a) (ih (j+1)) (by positivity) (by positivity)

theorem lowerAt_sound {C sigma : ℕ} (P : Profiles C sigma)
    (lo : Fin C → ℕ → Weight) (hlo : ∀ c j a, lo c j ≤ P c j a)
    (j : ℕ) (p v : Word sigma) (c : Fin C) :
    lowerAt P lo j p v.length c ≤ wordProbability P c j (p++v) := by
  rw [lowerAt,wordProbability_append]
  exact mul_le_mul_of_nonneg_left (probability_lower P lo hlo c (j+p.length) v) zero_le

theorem upperAt_sound {C sigma : ℕ} (P : Profiles C sigma)
    (hi : Fin C → ℕ → Weight) (hhi : ∀ c j a, P c j a ≤ hi c j)
    (j : ℕ) (p v : Word sigma) (c : Fin C) :
    wordProbability P c j (p++v) ≤ upperAt P hi j p v.length c := by
  rw [upperAt,wordProbability_append]
  exact mul_le_mul_of_nonneg_left (probability_upper P hi hhi c (j+p.length) v) zero_le

theorem branchLower_sound {C sigma : ℕ} (P : Profiles C sigma)
    (lo : Fin C → ℕ → Weight) (hlo : ∀ c j a, lo c j ≤ P c j a)
    (j : ℕ) (p v : Word sigma) :
    branchLower P lo j p v.length ≤ branchScore P j (p++v) := by
  unfold branchLower branchScore
  apply Finset.sup_le
  intro c hc
  exact (lowerAt_sound P lo hlo j p v c).trans (Finset.le_sup (f := fun c => wordProbability P c j (p ++ v)) hc)

theorem branchUpper_sound {C sigma : ℕ} (P : Profiles C sigma)
    (hi : Fin C → ℕ → Weight) (hhi : ∀ c j a, P c j a ≤ hi c j)
    (j : ℕ) (p v : Word sigma) :
    branchScore P j (p++v) ≤ branchUpper P hi j p v.length := by
  unfold branchUpper branchScore
  apply Finset.sup_le
  intro c hc
  exact (upperAt_sound P hi hhi j p v c).trans (Finset.le_sup hc)

theorem lowerFilled_sound {C sigma : ℕ} (P : Profiles C sigma)
    (lo : Fin C → ℕ → Weight) (hlo : ∀ c j a, lo c j ≤ P c j a)
    (j : ℕ) (eps : Weight) (p v : Word sigma) :
    filled eps (branchLower P lo j p v.length) ≤
      filled eps (branchScore P j (p++v)) := by
  exact max_le_max_left _ (branchLower_sound P lo hlo j p v)

theorem upperFilled_sound {C sigma : ℕ} (P : Profiles C sigma)
    (hi : Fin C → ℕ → Weight) (hhi : ∀ c j a, P c j a ≤ hi c j)
    (j : ℕ) (eps : Weight) (p v : Word sigma) :
    filled eps (branchScore P j (p++v)) ≤
      filled eps (branchUpper P hi j p v.length) := by
  exact max_le_max_left _ (branchUpper_sound P hi hhi j p v)

theorem inactive_prefix_prunable {C sigma : ℕ} (P : Profiles C sigma)
    (hi : Fin C → ℕ → Weight) (hhi : ∀ c j a, P c j a ≤ hi c j)
    (j : ℕ) (eps : Weight) (p v : Word sigma)
    (hupper : branchUpper P hi j p v.length ≤ eps) :
    ¬ active P j eps (p++v) := by
  unfold active
  exact not_lt_of_ge ((branchUpper_sound P hi hhi j p v).trans hupper)

theorem exact_leaf_probability {C sigma : ℕ} (P : Profiles C sigma)
    (lo hi : Fin C → ℕ → Weight) (j : ℕ) (p : Word sigma) :
    branchLower P lo j p 0 = branchScore P j p ∧
    branchUpper P hi j p 0 = branchScore P j p := by
  constructor
  · unfold branchLower branchScore
    apply congrArg ((Finset.univ : Finset (Fin C)).sup)
    funext c
    simp [lowerAt, suffixProduct]
  · unfold branchUpper branchScore
    apply congrArg ((Finset.univ : Finset (Fin C)).sup)
    funext c
    simp [upperAt, suffixProduct]

/-- A faithfully supplied score-box certificate is safe on any completion.
    The paper proves the vertex and grouped MI envelopes analytically. -/
theorem certified_prefix_upper {B C sigma : ℕ}
    (models : Fin B → Profiles C sigma)
    (lo hi : Fin B → Fin C → ℕ → Weight)
    (hlo : ∀ b c j a, lo b c j ≤ models b c j a)
    (hhi : ∀ b c j a, models b c j a ≤ hi b c j)
    (certificate : BoundCertificate B) (j : ℕ) (eps : Weight)
    (p v : Word sigma) :
    certificate.information (fun b => filled eps (branchScore (models b) j (p++v))) ≤
    certificate.envelope
      (fun b => filled eps (branchLower (models b) (lo b) j p v.length))
      (fun b => filled eps (branchUpper (models b) (hi b) j p v.length)) := by
  apply certificate.sound
  intro b
  exact ⟨lowerFilled_sound (models b) (lo b) (hlo b) j eps p v,
         upperFilled_sound (models b) (hi b) (hhi b) j eps p v⟩

theorem certified_prune {B C sigma : ℕ}
    (models : Fin B → Profiles C sigma)
    (lo hi : Fin B → Fin C → ℕ → Weight)
    (hlo : ∀ b c j a, lo b c j ≤ models b c j a)
    (hhi : ∀ b c j a, models b c j a ≤ hi b c j)
    (certificate : BoundCertificate B) (j : ℕ) (eps : Weight)
    (p v : Word sigma) (cutoff : ℝ)
    (hcut : certificate.envelope
      (fun b => filled eps (branchLower (models b) (lo b) j p v.length))
      (fun b => filled eps (branchUpper (models b) (hi b) j p v.length)) ≤ cutoff) :
    certificate.information (fun b => filled eps (branchScore (models b) j (p++v))) ≤ cutoff := by
  exact (certified_prefix_upper models lo hi hlo hhi certificate j eps p v).trans hcut

/-- If every unvisited word is bounded above by the next emitted score, the
    emission cannot be beaten; this is the step used by best-first ranking. -/
theorem no_unseen_better {α : Type*} (f : α → ℝ) (unseen : Finset α)
    (next : α) (h : ∀ w ∈ unseen, f w ≤ f next) :
    ∀ w ∈ unseen, ¬ f next < f w := by
  intro w hw
  exact not_lt_of_ge (h w hw)
end OnlineMIChallenge
