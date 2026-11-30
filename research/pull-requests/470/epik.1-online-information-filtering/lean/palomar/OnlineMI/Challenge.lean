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
    (lo : Fin C → ℕ → Weight) (j : ℕ) (prefix : Word sigma)
    (h : ℕ) (c : Fin C) : Weight :=
  wordProbability P c j prefix * suffixProduct lo c (j+prefix.length) h

def upperAt {C sigma : ℕ} (P : Profiles C sigma)
    (hi : Fin C → ℕ → Weight) (j : ℕ) (prefix : Word sigma)
    (h : ℕ) (c : Fin C) : Weight :=
  wordProbability P c j prefix * suffixProduct hi c (j+prefix.length) h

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
  sorry

theorem suffixProduct_length_zero {C : ℕ} (b : Fin C → ℕ → Weight)
    (c : Fin C) (j : ℕ) : suffixProduct b c j 0 = 1 := rfl

theorem probability_lower {C sigma : ℕ} (P : Profiles C sigma)
    (lo : Fin C → ℕ → Weight)
    (hlo : ∀ c j a, lo c j ≤ P c j a)
    (c : Fin C) (j : ℕ) (w : Word sigma) :
    suffixProduct lo c j w.length ≤ wordProbability P c j w := by
  sorry

theorem probability_lower {C sigma : ℕ} (P : Profiles C sigma)
    (lo : Fin C → ℕ → Weight)
    (hlo : ∀ c j a, lo c j ≤ P c j a)
    (c : Fin C) (j : ℕ) (w : Word sigma) :
    suffixProduct lo c j w.length ≤ wordProbability P c j w := by
  sorry

theorem probability_upper {C sigma : ℕ} (P : Profiles C sigma)
    (hi : Fin C → ℕ → Weight)
    (hhi : ∀ c j a, P c j a ≤ hi c j)
    (c : Fin C) (j : ℕ) (w : Word sigma) :
    wordProbability P c j w ≤ suffixProduct hi c j w.length := by
  sorry

theorem lowerAt_sound {C sigma : ℕ} (P : Profiles C sigma)
    (lo : Fin C → ℕ → Weight) (hlo : ∀ c j a, lo c j ≤ P c j a)
    (j : ℕ) (p v : Word sigma) (c : Fin C) :
    lowerAt P lo j p v.length c ≤ wordProbability P c j (p++v) := by
  sorry

theorem upperAt_sound {C sigma : ℕ} (P : Profiles C sigma)
    (hi : Fin C → ℕ → Weight) (hhi : ∀ c j a, P c j a ≤ hi c j)
    (j : ℕ) (p v : Word sigma) (c : Fin C) :
    wordProbability P c j (p++v) ≤ upperAt P hi j p v.length c := by
  sorry

theorem branchLower_sound {C sigma : ℕ} (P : Profiles C sigma)
    (lo : Fin C → ℕ → Weight) (hlo : ∀ c j a, lo c j ≤ P c j a)
    (j : ℕ) (p v : Word sigma) :
    branchLower P lo j p v.length ≤ branchScore P j (p++v) := by
  sorry

theorem branchUpper_sound {C sigma : ℕ} (P : Profiles C sigma)
    (hi : Fin C → ℕ → Weight) (hhi : ∀ c j a, P c j a ≤ hi c j)
    (j : ℕ) (p v : Word sigma) :
    branchScore P j (p++v) ≤ branchUpper P hi j p v.length := by
  sorry

theorem lowerFilled_sound {C sigma : ℕ} (P : Profiles C sigma)
    (lo : Fin C → ℕ → Weight) (hlo : ∀ c j a, lo c j ≤ P c j a)
    (j : ℕ) (eps : Weight) (p v : Word sigma) :
    filled eps (branchLower P lo j p v.length) ≤
      filled eps (branchScore P j (p++v)) := by
  sorry

theorem upperFilled_sound {C sigma : ℕ} (P : Profiles C sigma)
    (hi : Fin C → ℕ → Weight) (hhi : ∀ c j a, P c j a ≤ hi c j)
    (j : ℕ) (eps : Weight) (p v : Word sigma) :
    filled eps (branchScore P j (p++v)) ≤
      filled eps (branchUpper P hi j p v.length) := by
  sorry

theorem inactive_prefix_prunable {C sigma : ℕ} (P : Profiles C sigma)
    (hi : Fin C → ℕ → Weight) (hhi : ∀ c j a, P c j a ≤ hi c j)
    (j : ℕ) (eps : Weight) (p v : Word sigma)
    (hupper : branchUpper P hi j p v.length ≤ eps) :
    ¬ active P j eps (p++v) := by
  sorry

theorem exact_leaf_probability {C sigma : ℕ} (P : Profiles C sigma)
    (lo hi : Fin C → ℕ → Weight) (j : ℕ) (p : Word sigma) :
    branchLower P lo j p 0 = branchScore P j p ∧
    branchUpper P hi j p 0 = branchScore P j p := by
  sorry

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
  sorry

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
  sorry

theorem no_unseen_better {α : Type*} (f : α → ℝ) (unseen : Finset α)
    (next : α) (h : ∀ w ∈ unseen, f w ≤ f next) :
    ∀ w ∈ unseen, ¬ f next < f w := by
  sorry
end OnlineMIChallenge
