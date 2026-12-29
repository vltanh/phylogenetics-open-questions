module

public import Mathlib

@[expose] public section

namespace AstralRatio

/-- Quartet coordinates are relabelled so that the central resolution is 0.
    A single exceptional input has resolution 1; two exceptional inputs have
    the distinct resolutions 1 and 2. State 3 records no displayed quartet;
    it costs k and is only an internal representation for arbitrary candidates. -/
inductive SiteKind where
  | fixed
  | single
  | double
  deriving DecidableEq, Fintype

def errorCount : SiteKind → ℚ
  | .fixed => 0
  | .single => 1
  | .double => 2

def siteCost (k : ℕ) (s : SiteKind) (r : Fin 4) : ℚ :=
  match s with
  | .fixed => if r = 0 then 0 else k
  | .single => if r = 0 then 1 else if r = 1 then (k : ℚ) - 1 else k
  | .double => if r = 0 then 2 else if r = 3 then k else (k : ℚ) - 1

def gain (k : ℕ) (s : SiteKind) (r : Fin 4) : ℚ :=
  siteCost k s r - errorCount s

@[simp] theorem zero_gain (k : ℕ) (s : SiteKind) : gain k s 0 = 0 := by
  cases s <;> simp [gain, siteCost, errorCount]

@[simp] theorem single_gain (k : ℕ) : gain k .single 1 = (k : ℚ) - 2 := by
  simp [gain, siteCost, errorCount]
  ring

theorem double_gain (k : ℕ) (r : Fin 4) (hr : r = 1 ∨ r = 2) :
    gain k .double r = (k : ℚ) - 3 := by
  rcases hr with rfl | rfl <;> simp [gain, siteCost, errorCount] <;> ring

theorem gain_nonneg (k : ℕ) (hk : 3 ≤ k) (s : SiteKind) (r : Fin 4) :
    0 ≤ gain k s r := by
  have hkr : (3 : ℚ) ≤ k := by exact_mod_cast hk
  cases s <;> fin_cases r <;> simp [gain, siteCost, errorCount] <;> linarith

theorem gain_pos (k : ℕ) (hk : 4 ≤ k) (s : SiteKind) (r : Fin 4)
    (hr : r ≠ 0) : 0 < gain k s r := by
  have hkr : (4 : ℚ) ≤ k := by exact_mod_cast hk
  cases s <;> fin_cases r <;> simp [gain, siteCost, errorCount] at hr ⊢ <;> linarith

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

def totalCost (k : ℕ) (kind : Q → SiteKind) (r : Q → Fin 4) : ℚ :=
  ∑ q, siteCost k (kind q) (r q)

def baselineCost (kind : Q → SiteKind) : ℚ := ∑ q, errorCount (kind q)

theorem cost_decomposition (k : ℕ) (kind : Q → SiteKind) (r : Q → Fin 4) :
    totalCost k kind r = baselineCost kind + ∑ q, gain k (kind q) (r q) := by
  simp [totalCost, baselineCost, gain, Finset.sum_sub_distrib]

theorem central_optimal (k : ℕ) (hk : 3 ≤ k) (kind : Q → SiteKind)
    (r : Q → Fin 4) : baselineCost kind ≤ totalCost k kind r := by
  rw [cost_decomposition]
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun q _ => gain_nonneg k hk _ _))

theorem central_unique (k : ℕ) (hk : 4 ≤ k) (kind : Q → SiteKind)
    (r : Q → Fin 4) (heq : totalCost k kind r = baselineCost kind) :
    r = fun _ => 0 := by
  have hz : ∑ q, gain k (kind q) (r q) = 0 := by
    rw [cost_decomposition] at heq
    linarith
  have hn : ∀ q ∈ (Finset.univ : Finset Q), 0 ≤ gain k (kind q) (r q) :=
    fun q _ => gain_nonneg k (by omega) _ _
  funext q
  by_contra hr
  have hp := gain_pos k hk (kind q) (r q) hr
  have hle : gain k (kind q) (r q) ≤ ∑ z, gain k (kind z) (r z) :=
    Finset.single_le_sum hn (Finset.mem_univ q)
  linarith

/-- A forced crossing cut supplies two disjoint sets of quartet coordinates:
    stationary partners have gap k-2, movable partners have gap k-3. -/
theorem forced_cost (k : ℕ) (hk : 3 ≤ k) (kind : Q → SiteKind)
    (r : Q → Fin 4) (E F : Finset Q) (hEF : Disjoint E F)
    (hE : ∀ q ∈ E, kind q = .single ∧ r q = 1)
    (hF : ∀ q ∈ F, kind q = .double ∧ (r q = 1 ∨ r q = 2)) :
    baselineCost kind + E.card * ((k : ℚ) - 2) + F.card * ((k : ℚ) - 3)
      ≤ totalCost k kind r := by
  have hsumE : ∑ q ∈ E, gain k (kind q) (r q) =
      E.card * ((k : ℚ) - 2) := by
    calc
      _ = ∑ _q ∈ E, ((k : ℚ) - 2) := by
        apply Finset.sum_congr rfl
        intro q hq
        rcases hE q hq with ⟨hs, hr⟩
        simp [hs, hr]
      _ = _ := by simp <;> ring
  have hsumF : ∑ q ∈ F, gain k (kind q) (r q) =
      F.card * ((k : ℚ) - 3) := by
    calc
      _ = ∑ _q ∈ F, ((k : ℚ) - 3) := by
        apply Finset.sum_congr rfl
        intro q hq
        rcases hF q hq with ⟨hs, hr⟩
        simpa only [hs] using double_gain k (r q) hr
      _ = _ := by simp <;> ring
  have hle : ∑ q ∈ E ∪ F, gain k (kind q) (r q)
      ≤ ∑ q, gain k (kind q) (r q) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    intro q _ _
    exact gain_nonneg k hk _ _
  rw [Finset.sum_union hEF, hsumE, hsumF] at hle
  rw [cost_decomposition]
  linarith

theorem attained_cost (k : ℕ) (kind : Q → SiteKind) (r : Q → Fin 4)
    (E F : Finset Q) (hEF : Disjoint E F)
    (hE : ∀ q ∈ E, kind q = .single ∧ r q = 1)
    (hF : ∀ q ∈ F, kind q = .double ∧ (r q = 1 ∨ r q = 2))
    (hrest : ∀ q, q ∉ E ∪ F → r q = 0) :
    totalCost k kind r = baselineCost kind +
      E.card * ((k : ℚ) - 2) + F.card * ((k : ℚ) - 3) := by
  rw [cost_decomposition]
  have heq : ∑ q, gain k (kind q) (r q) =
      ∑ q ∈ E ∪ F, gain k (kind q) (r q) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro q _ hq
    simp [hrest q hq]
  rw [heq, Finset.sum_union hEF]
  have he : ∑ q ∈ E, gain k (kind q) (r q) = E.card * ((k : ℚ) - 2) := by
    calc
      _ = ∑ _q ∈ E, ((k : ℚ) - 2) := by
        apply Finset.sum_congr rfl
        intro q hq
        rcases hE q hq with ⟨hs, hr⟩
        simp [hs, hr]
      _ = _ := by simp <;> ring
  have hf : ∑ q ∈ F, gain k (kind q) (r q) = F.card * ((k : ℚ) - 3) := by
    calc
      _ = ∑ _q ∈ F, ((k : ℚ) - 3) := by
        apply Finset.sum_congr rfl
        intro q hq
        rcases hF q hq with ⟨hs, hr⟩
        simpa only [hs] using double_gain k (r q) hr
      _ = _ := by simp <;> ring
  rw [he, hf]
  ring

/-- A finite Hamming distance, hence in particular quartet distance. -/
def hamming {R : Type*} [DecidableEq R] (s t : Q → R) : ℚ :=
  ∑ q, if s q = t q then 0 else 1

@[simp] theorem hamming_self {R : Type*} [DecidableEq R] (s : Q → R) :
    hamming s s = 0 := by simp [hamming]

theorem hamming_symm {R : Type*} [DecidableEq R] (s t : Q → R) :
    hamming s t = hamming t s := by
  apply Finset.sum_congr rfl
  intro q _
  by_cases h : s q = t q <;> simp [hamming, h, eq_comm]

theorem hamming_triangle {R : Type*} [DecidableEq R] (s t u : Q → R) :
    hamming s u ≤ hamming s t + hamming t u := by
  unfold hamming
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro q _
  by_cases hst : s q = t q <;> by_cases htu : t q = u q <;>
    by_cases hsu : s q = u q <;> simp_all

/-- The finite-k refinement of the metric medoid argument. It is stated in
    multiplied form to avoid division and a positive-cost side condition. -/
theorem medoid_bound {X : Type*} (d : X → X → ℚ) (k : ℕ) (hk : 0 < k)
    (p : Fin k → X) (center : X)
    (hself : ∀ x, d x x = 0)
    (hsymm : ∀ x y, d x y = d y x)
    (htriangle : ∀ x y z, d x z ≤ d x y + d y z) :
    ∃ i : Fin k, (k : ℚ) * (∑ j, d (p i) (p j)) ≤
      2 * ((k : ℚ) - 1) * (∑ i, d (p i) center) := by
  classical
  let f : Fin k → ℚ := fun i => d (p i) center
  have hpair : ∀ i j, d (p i) (p j) ≤
      f i + f j - if i = j then 2 * f i else 0 := by
    intro i j
    by_cases h : i = j
    · subst j
      simp [hself, two_mul]
    · simpa [f, h, hsymm center (p j)] using htriangle (p i) center (p j)
  have htotal : (∑ i, ∑ j, d (p i) (p j)) ≤
      2 * ((k : ℚ) - 1) * ∑ i, f i := by
    calc
      _ ≤ ∑ i, ∑ j, (f i + f j - if i = j then 2 * f i else 0) := by
        apply Finset.sum_le_sum
        intro i _
        exact Finset.sum_le_sum (fun j _ => hpair i j)
      _ = 2 * ((k : ℚ) - 1) * ∑ i, f i := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        simp [← Finset.mul_sum, ← Finset.sum_mul]
        ring
  by_contra h
  push_neg at h
  let i₀ : Fin k := ⟨0, hk⟩
  have hstrict : (∑ _i : Fin k, 2 * ((k : ℚ) - 1) * (∑ j, f j)) <
      ∑ i : Fin k, (k : ℚ) * (∑ j, d (p i) (p j)) := by
    apply Finset.sum_lt_sum
    · intro i _
      exact le_of_lt (h i)
    · exact ⟨i₀, Finset.mem_univ _, h i₀⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum] at hstrict
  have hkq : (0 : ℚ) < k := by exact_mod_cast hk
  have hm := mul_le_mul_of_nonneg_left htotal (le_of_lt hkq)
  linarith

end AstralRatio
