import Mathlib

-- BEGIN SHARED DEFINITIONS
open scoped NNReal

namespace QuartetCalibration

abbrev Split (n : ℕ) := {p : Fin n × Fin n //
  0 < p.1.val ∧ p.1.val < p.2.val ∧ (1 < p.1.val ∨ p.2.val + 1 < n)}

abbrev Quartet (n : ℕ) := {q : Fin 4 → Fin n // Function.Injective q}

def inside {n : ℕ} (s : Split n) (x : Fin n) : Prop :=
  s.val.1.val ≤ x.val ∧ x.val ≤ s.val.2.val

instance {n : ℕ} (s : Split n) (x : Fin n) : Decidable (inside s x) :=
  inferInstanceAs (Decidable (_ ∧ _))

def displays {n : ℕ} (s : Split n) (q : Quartet n) : Prop :=
  (inside s (q.val 0) ∧ inside s (q.val 1) ∧
    ¬inside s (q.val 2) ∧ ¬inside s (q.val 3)) ∨
  (¬inside s (q.val 0) ∧ ¬inside s (q.val 1) ∧
    inside s (q.val 2) ∧ inside s (q.val 3))

instance {n : ℕ} (s : Split n) (q : Quartet n) : Decidable (displays s q) :=
  inferInstanceAs (Decidable (_ ∨ _))

def support {n : ℕ} (q : Quartet n) : Finset (Split n) :=
  Finset.univ.filter (fun s => displays s q)

def profile {n : ℕ} (w : Split n → ℝ≥0) (q : Quartet n) : ℝ≥0 :=
  ∑ s ∈ support q, w s

def spike {n : ℕ} (s : Split n) (x : ℝ≥0) : Split n → ℝ≥0 :=
  fun t => if t = s then x else 0

def Preserves {n : ℕ} (F : Quartet n → ℝ≥0 → ℝ≥0) : Prop :=
  ∀ w : Split n → ℝ≥0, ∃ v : Split n → ℝ≥0,
    ∀ q : Quartet n, profile v q = F q (profile w q)

def ZeroFixing {n : ℕ} (F : Quartet n → ℝ≥0 → ℝ≥0) : Prop :=
  ∀ q, F q 0 = 0

def mkSplit {n : ℕ} (a b : ℕ) (ha : a < n) (hb : b < n)
    (h0 : 0 < a) (hab : a < b) (hside : 1 < a ∨ b + 1 < n) : Split n :=
  ⟨(⟨a, ha⟩, ⟨b, hb⟩), h0, hab, hside⟩

def mkQuartet {n : ℕ} (a b c d : ℕ)
    (ha : a < n) (hb : b < n) (hc : c < n) (hd : d < n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : Quartet n :=
  ⟨![⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩], by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩

def corner {n : ℕ} (s : Split n) : Quartet n := by
  let a := s.val.1.val
  let b := s.val.2.val
  have hs := s.property
  have ha := s.val.1.isLt
  have hb := s.val.2.isLt
  if h : b + 1 < n then
    exact mkQuartet a b (a - 1) (b + 1)
      ha hb (by omega) h (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
  else
    exact mkQuartet a b (a - 1) 0
      ha hb (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)

def baseSplit {n : ℕ} (hn : 5 ≤ n) : Split n :=
  mkSplit 1 2 (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))

def wrapSplit {n : ℕ} (hn : 5 ≤ n) : Split n :=
  mkSplit 1 (n - 2) (by omega) (by omega) (by omega) (by omega)
    (Or.inr (by omega))

def farSplit {n : ℕ} (hn : 5 ≤ n) : Split n :=
  mkSplit 3 4 (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))

def sharedQuartet {n : ℕ} (hn : 5 ≤ n) : Quartet n :=
  mkQuartet 1 2 0 (n - 1) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

def loss {n : ℕ} (β : Quartet n → ℝ) (y : Quartet n → ℝ≥0)
    (w : Split n → ℝ≥0) : ℝ :=
  ∑ q : Quartet n, β q * ((profile w q : ℝ) - y q) ^ 2

end QuartetCalibration
-- END SHARED DEFINITIONS

open scoped NNReal

namespace QuartetCalibrationChallenge
open QuartetCalibration

theorem displays_corner_iff {n : ℕ} (s t : Split n) :
    displays t (corner s) ↔ t = s := by
  sorry

theorem profile_corner {n : ℕ} (w : Split n → ℝ≥0) (s : Split n) :
    profile w (corner s) = w s := by
  sorry

theorem overlap_to_base {n : ℕ} (hn : 5 ≤ n) (s : Split n) :
    (∃ q : Quartet n, displays s q ∧ displays (baseSplit hn) q) ∨
    ∃ (t : Split n) (q r : Quartet n),
      displays s q ∧ displays t q ∧ displays t r ∧ displays (baseSplit hn) r := by
  sorry

theorem nnreal_additive_linear (f : ℝ≥0 → ℝ≥0) (h0 : f 0 = 0)
    (ha : ∀ x y, f (x + y) = f x + f y) :
    ∀ x, f x = f 1 * x := by
  sorry

theorem preservation_identity {n : ℕ} (F : Quartet n → ℝ≥0 → ℝ≥0)
    (hF : Preserves F) (w : Split n → ℝ≥0) (q : Quartet n) :
    F q (profile w q) = profile (fun s => F (corner s) (w s)) q := by
  sorry

theorem calibration_on_split {n : ℕ} (F : Quartet n → ℝ≥0 → ℝ≥0)
    (h0 : ZeroFixing F) (hF : Preserves F) (s : Split n) (q : Quartet n)
    (hd : displays s q) (x : ℝ≥0) : F q x = F (corner s) x := by
  sorry

theorem calibration_rigidity {n : ℕ} (hn : 5 ≤ n)
    (F : Quartet n → ℝ≥0 → ℝ≥0) (h0 : ZeroFixing F) :
    Preserves F ↔ ∃ c : ℝ≥0, ∀ q : Quartet n,
      (∃ s : Split n, displays s q) → ∀ x : ℝ≥0, F q x = c * x := by
  sorry

theorem diagonal_rigidity {n : ℕ} (hn : 5 ≤ n) (d : Quartet n → ℝ≥0) :
    Preserves (fun q x => d q * x) ↔ ∃ c : ℝ≥0, ∀ q : Quartet n,
      (∃ s : Split n, displays s q) → d q = c := by
  sorry

theorem uniform_preserves_four (f : ℝ≥0 → ℝ≥0) (h0 : f 0 = 0) :
    Preserves (n := 4) (fun _ => f) := by
  sorry

theorem square_fails {n : ℕ} (hn : 5 ≤ n) :
    ¬Preserves (n := n) (fun _ x => x ^ 2) := by
  sorry

theorem saturation_fails {n : ℕ} (hn : 5 ≤ n) :
    ¬Preserves (n := n) (fun _ x => x / (1 + x)) := by
  sorry

theorem weighted_loss_identifies {n : ℕ} (β : Quartet n → ℝ)
    (hβ : ∀ q, 0 ≤ β q) (hcorner : ∀ s : Split n, 0 < β (corner s))
    (u w : Split n → ℝ≥0) : loss β (profile u) w = 0 ↔ w = u := by
  sorry

theorem loss_nonneg {n : ℕ} (β : Quartet n → ℝ) (hβ : ∀ q, 0 ≤ β q)
    (y : Quartet n → ℝ≥0) (w : Split n → ℝ≥0) : 0 ≤ loss β y w := by
  sorry

theorem weighted_loss_minimizer {n : ℕ} (β : Quartet n → ℝ)
    (hβ : ∀ q, 0 ≤ β q) (hcorner : ∀ s : Split n, 0 < β (corner s))
    (u w : Split n → ℝ≥0) :
    (∀ v : Split n → ℝ≥0, loss β (profile u) w ≤ loss β (profile u) v) ↔ w = u := by
  sorry

end QuartetCalibrationChallenge
