import AnchorConsistency.Defs

noncomputable section
open scoped BigOperators
namespace AnchorConsistency

variable {R : Type*} [Fintype R] [DecidableEq R]

/-- Every actual alignment induces a finite set of matched residue pairs. -/
theorem alignment_score_error (P Q : Matrix R R ℝ) {η : ℝ}
    (hη : 0 ≤ η) (hclose : EntryClose P Q η) (pairs : Finset (R × R))
    {B : ℕ} (hcard : pairs.card ≤ B) :
    |alignmentScore P pairs - alignmentScore Q pairs| ≤ (B : ℝ) * η := by
  unfold alignmentScore
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ p ∈ pairs, |P p.1 p.2 - Q p.1 p.2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ pairs, η := Finset.sum_le_sum (fun p hp => hclose p.1 p.2)
    _ = (pairs.card : ℝ) * η := by simp
    _ ≤ (B : ℝ) * η := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hη

/-- An exact optimizer for perturbed scores has twice the uniform score error
as its regret bound. This statement does not assert global optimality of a
progressive alignment heuristic. -/
theorem optimizer_regret {A : Type*} (score approx : A → ℝ) {E : ℝ}
    (herr : ∀ a, |score a - approx a| ≤ E) (chosen : A)
    (hchosen : ∀ a, approx a ≤ approx chosen) (a : A) :
    score a - score chosen ≤ 2 * E := by
  have ha := abs_le.mp (herr a)
  have hc := abs_le.mp (herr chosen)
  have h := hchosen a
  linarith

theorem alignment_optimizer_regret {A : Type*} (P Q : Matrix R R ℝ)
    (pairs : A → Finset (R × R)) {η : ℝ} (hη : 0 ≤ η) (hclose : EntryClose P Q η)
    {B : ℕ} (hcard : ∀ a, (pairs a).card ≤ B) (chosen : A)
    (hchosen : ∀ a, alignmentScore Q (pairs a) ≤ alignmentScore Q (pairs chosen)) (a : A) :
    alignmentScore P (pairs a) - alignmentScore P (pairs chosen) ≤ 2 * (B : ℝ) * η := by
  have h := optimizer_regret (fun a => alignmentScore P (pairs a))
    (fun a => alignmentScore Q (pairs a))
    (fun a => alignment_score_error P Q hη hclose (pairs a) (hcard a)) chosen hchosen a
  simpa only [mul_assoc] using h

theorem unique_optimizer_recovery {A : Type*} (score approx : A → ℝ) {E : ℝ}
    (herr : ∀ a, |score a - approx a| ≤ E) (best chosen : A)
    (hchosen : ∀ a, approx a ≤ approx chosen)
    (hgap : ∀ a, a ≠ best → 2 * E < score best - score a) : chosen = best := by
  by_contra hne
  have h₁ := optimizer_regret score approx herr chosen hchosen best
  have h₂ := hgap chosen hne
  linarith

/-- Keep every candidate within twice the score-error bound of an approximate
maximum. All exactly tied true optimizers survive this screen. -/
def SafeCandidate {A : Type*} (approx : A → ℝ) (chosen : A) (E : ℝ) (a : A) : Prop :=
  approx chosen - approx a ≤ 2 * E

theorem true_optimizer_is_safe {A : Type*} (score approx : A → ℝ) {E : ℝ}
    (herr : ∀ a, |score a - approx a| ≤ E) (chosen best : A)
    (hbest : ∀ a, score a ≤ score best) : SafeCandidate approx chosen E best := by
  have hb := abs_le.mp (herr best)
  have hc := abs_le.mp (herr chosen)
  have h := hbest chosen
  unfold SafeCandidate
  linarith

theorem safe_candidate_regret {A : Type*} (score approx : A → ℝ) {E : ℝ}
    (herr : ∀ a, |score a - approx a| ≤ E) (chosen best a : A)
    (hchosen : ∀ b, approx b ≤ approx chosen) (hsafe : SafeCandidate approx chosen E a) :
    score best - score a ≤ 4 * E := by
  have hb := abs_le.mp (herr best)
  have ha := abs_le.mp (herr a)
  have hc := hchosen best
  unfold SafeCandidate at hsafe
  linarith

/-- A gap only to strictly suboptimal candidates suffices: exact ties need no
separation from one another. The safe screen then equals the complete true
optimizer set, even if approximation breaks individual ties. -/
theorem safe_set_exact {A : Type*} (score approx : A → ℝ) {E : ℝ}
    (herr : ∀ a, |score a - approx a| ≤ E) (chosen best : A)
    (hchosen : ∀ a, approx a ≤ approx chosen) (hbest : ∀ a, score a ≤ score best)
    (hgap : ∀ a, score a < score best → 4 * E < score best - score a) (a : A) :
    SafeCandidate approx chosen E a ↔ score a = score best := by
  constructor
  · intro hsafe
    have hbound := safe_candidate_regret score approx herr chosen best a hchosen hsafe
    have hle := hbest a
    by_contra hne
    have hlt : score a < score best := lt_of_le_of_ne hle hne
    have hstrict := hgap a hlt
    linarith
  · intro heq
    exact true_optimizer_is_safe score approx herr chosen a (fun b => by rw [heq]; exact hbest b)

end AnchorConsistency
