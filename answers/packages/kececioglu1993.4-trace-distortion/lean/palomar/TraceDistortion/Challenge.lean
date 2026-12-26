module
public import Mathlib
@[expose] public noncomputable section
-- BEGIN SHARED DEFINITIONS
namespace TraceDistortion
open scoped BigOperators

/-- Retained sites are numbered in an order extending each row. Matches have canonical row order. -/
structure Instance (n r m : ℕ) where
  row : Fin n → Fin r
  left : Fin m → Fin n
  right : Fin m → Fin n
  different : ∀ e, row (left e) < row (right e)
  weight : Fin m → ℚ
  positive : ∀ e, 0 < weight e

abbrev Labels (n : ℕ) := Fin n → ℕ
def Ordered {n r m} (I : Instance n r m) (t : Labels n) : Prop :=
  ∀ u v, I.row u = I.row v → u < v → t u < t v
def gap (a b : ℕ) : ℕ := max a b - min a b
def edgeGap {n r m} (I : Instance n r m) (t : Labels n) (e : Fin m) : ℕ :=
  gap (t (I.left e)) (t (I.right e))
def total {n r m} (I : Instance n r m) : ℚ := ∑ e, I.weight e
def distortion {n r m} (I : Instance n r m) (t : Labels n) : ℚ :=
  ∑ e, I.weight e * edgeGap I t e
def score {n r m} (I : Instance n r m) (t : Labels n) : ℚ :=
  ∑ e, if t (I.left e) = t (I.right e) then I.weight e else 0
def potential {n r m} (I : Instance n r m) (t : Labels n) (K : ℕ) : ℚ :=
  (∑ e, I.weight e * ((K - edgeGap I t e : ℕ) : ℚ)) / (K : ℚ)^2
def shifted {n r m K} (I : Instance n r m) (t : Labels n) (s : Fin r → Fin K) : Labels n :=
  fun v => t v + (s (I.row v)).val
def rank {n r m} (I : Instance n r m) (v : Fin n) : ℕ :=
  (Finset.univ.filter (fun u => I.row u = I.row v ∧ u < v)).card
def lengthAt {n r m} (I : Instance n r m) (i : Fin r) : ℕ :=
  (Finset.univ.filter (fun u => I.row u = i)).card
def consecutive {n r m} (I : Instance n r m) (u v : Fin n) : Prop :=
  I.row u = I.row v ∧ u < v ∧ ¬∃ z, I.row z = I.row u ∧ u < z ∧ z < v
abbrev Cut (n : ℕ) := Fin n → Fin n → Bool
def side {n} (c : Cut n) (v : Fin n) (h : ℕ) : Bool :=
  if h = 0 then true else if hh : h < n then c v ⟨h, hh⟩ else false
def cutLabel {n} (c : Cut n) (v : Fin n) : ℕ :=
  ((Finset.range n).filter (fun h => h ≠ 0 ∧ side c v h = true)).card
def violates (a b : Bool) : ℚ := if a && !b then 1 else 0
def cutCost {n r m} (I : Instance n r m) (c : Cut n) : ℚ := by
  classical
  let H := 1 + ((n - 1 : ℕ) : ℚ) * total I
  let vertical : ℚ := ∑ v : Fin n, ∑ h ∈ Finset.range n,
    violates (side c v (h+1)) (side c v h)
  let strict : ℚ := ∑ u : Fin n, ∑ v : Fin n,
    if consecutive I u v then ∑ h ∈ Finset.range n, violates (side c u h) (side c v (h+1)) else 0
  exact H * (vertical + strict) + ∑ e, I.weight e *
    ∑ h ∈ Finset.range n, (if side c (I.left e) h = side c (I.right e) h then 0 else 1)
def rowPairs (r : ℕ) : Finset (Fin r × Fin r) :=
  Finset.univ.filter (fun p => p.1 < p.2)
def pairScore {n r m} (I : Instance n r m) (t : Labels n) (p : Fin r × Fin r) : ℚ :=
  ∑ e, if (I.row (I.left e), I.row (I.right e)) = p ∧ t (I.left e) = t (I.right e)
    then I.weight e else 0
def pairBest {n r m} (I : Instance n r m) (p : Fin r × Fin r) (w : ℚ) : Prop :=
  (∃ t, Ordered I t ∧ pairScore I t p = w) ∧ ∀ t, Ordered I t → pairScore I t p ≤ w
/-- A forest admits a linear order in which every vertex has at most one earlier neighbor. -/
def Forest {r} (F : Finset (Fin r × Fin r)) : Prop :=
  F ⊆ rowPairs r ∧ ∃ height : Fin r ≃ Fin r, ∀ i : Fin r,
    (Finset.univ.filter fun j => height j < height i ∧ ((i,j) ∈ F ∨ (j,i) ∈ F)).card ≤ 1
def randomInstanceHits {k L : ℕ} (p : (Fin k × Fin k) → Fin L × Fin L)
    (t : Fin k → Fin L → ℕ) : ℕ :=
  ((rowPairs k).filter fun ij => t ij.1 (p ij).1 = t ij.2 (p ij).2).card

/-- An equation requires X(u) - X(v) = a - b. -/
structure System (r m q : ℕ) where
  u : Fin m → Fin r
  v : Fin m → Fin r
  uv : ∀ e, u e < v e
  a : Fin m → ℕ
  b : Fin m → ℕ
  ha : ∀ e, a e ≤ q
  hb : ∀ e, b e ≤ q
  w : Fin m → ℚ
  pos : ∀ e, 0 < w e

variable {r m q : ℕ}

def System.pay (A : System r m q) (x : Fin r → ℤ) (e : Fin m) : ℚ :=
  if x (A.u e) - x (A.v e) = (A.a e : ℤ) - A.b e then A.w e else 0

def System.value (A : System r m q) (x : Fin r → ℤ) := ∑ e, A.pay x e

def blockPos (a : ℕ) (ha : a ≤ q) (h : Fin q) : Fin (2*q) :=
  ⟨a+h, Nat.lt_of_lt_of_eq (Nat.add_lt_add_of_le_of_lt ha h.isLt) (two_mul q).symm⟩

def System.trace (A : System r m q) : Instance (r*(2*q)) r (m*q) where
  row z := (finProdFinEquiv.symm z).1
  left z :=
    let p := finProdFinEquiv.symm z
    finProdFinEquiv (A.u p.1, blockPos (A.a p.1) (A.ha p.1) p.2)
  right z :=
    let p := finProdFinEquiv.symm z
    finProdFinEquiv (A.v p.1, blockPos (A.b p.1) (A.hb p.1) p.2)
  different z := by simp only [Equiv.symm_apply_apply]; apply A.uv
  weight z := A.w (finProdFinEquiv.symm z).1
  positive z := A.pos _

def grid {s : ℕ} (t : Fin r → Fin s → ℕ) : Labels (r*s) :=
  fun z => t (finProdFinEquiv.symm z).1 (finProdFinEquiv.symm z).2

def System.hit (A : System r m q) (t : Fin r → Fin (2*q) → ℕ) (e : Fin m)
    (h : Fin q) : ℚ :=
  if t (A.u e) (blockPos (A.a e) (A.ha e) h) =
      t (A.v e) (blockPos (A.b e) (A.hb e) h) then A.w e else 0

/-- Matches belonging to the same pair of rows preserve and reflect position order. -/
def Compatible {n r m : ℕ} (I : Instance n r m) :=
  ∀ e f, I.row (I.left e) = I.row (I.left f) → I.row (I.right e) = I.row (I.right f) →
    (I.left e < I.left f ↔ I.right e < I.right f)

end TraceDistortion
-- END SHARED DEFINITIONS

namespace TraceDistortionChallenge
open TraceDistortion
open scoped BigOperators

theorem threshold_count (a b : ℕ) :
    (Finset.Ico (min a b) (max a b)).card = gap a b := by sorry

theorem shift_count (K d : ℕ) :
    ((Finset.range K).filter fun a => a+d < K).card = K-d := by sorry

theorem ordered_shift {n r m K : ℕ} (I : Instance n r m) (t : Labels n)
    (s : Fin r → Fin K) (ht : Ordered I t) : Ordered I (shifted I t s) := by sorry

theorem missed_weight (a b : ℕ) (w : ℚ) (hw : 0 ≤ w) :
    w - (if a=b then w else 0) ≤ w * gap a b := by sorry

theorem gap_cap (a b H : ℕ) (ha : a ≤ H) (hb : b ≤ H) (w : ℚ) (hw : 0 ≤ w) :
    w * gap a b ≤ (H : ℚ) * (w - (if a=b then w else 0)) := by sorry

theorem positive_part (K d : ℕ) : (K:ℚ) - d ≤ ((K-d:ℕ):ℚ) := by sorry

theorem cut_optimum {n r m : ℕ} (I : Instance n r m) (hn : 2 ≤ n)
    (c : Cut n) (hc : ∀ z, cutCost I c ≤ cutCost I z) :
    Ordered I (cutLabel c) ∧ cutCost I c = distortion I (cutLabel c) ∧
    (∀ t, Ordered I t → distortion I (cutLabel c) ≤ distortion I t) ∧
    total I - distortion I (cutLabel c) ≤ score I (cutLabel c) ∧
    (∀ t, Ordered I t → score I t ≤ total I - distortion I (cutLabel c) / (n-1 : ℚ)) := by sorry

theorem potential_bound {n r m : ℕ} (I : Instance n r m) (t : Labels n)
    (K : ℕ) (hK : 0 < K) :
    total I / K - distortion I t / (K:ℚ)^2 ≤ potential I t K := by sorry

theorem shift_rounding {n r m : ℕ} (I : Instance n r m) (t : Labels n)
    (ht : Ordered I t) (K : ℕ) (hK : 0 < K) :
    ∃ s : Fin r → Fin K, Ordered I (shifted I t s) ∧ potential I t K ≤ score I (shifted I t s) := by sorry

theorem finite_width {n r m : ℕ} (I : Instance n r m) (t : Labels n)
    (D : ℕ) (hD : ∀ e, edgeGap I t e ≤ D) (K : ℕ) (hK : 0 < K) :
    ∃ k, 0 < k ∧ k ≤ max 1 (2*D) ∧ potential I t K ≤ potential I t k := by sorry

theorem mean_certificate {n r m : ℕ} (I : Instance n r m) (t : Labels n)
    (ht : Ordered I t) (K : ℕ) (hK : 0 < K) (half : 2*distortion I t ≤ total I*K) :
    ∃ s : Fin r → Fin K, total I / (2*(K:ℚ)) ≤ score I (shifted I t s) := by sorry

theorem length_certificate {n r m : ℕ} (I : Instance n r m) (L : ℕ)
    (lengths : ∀ i, lengthAt I i ≤ L) (hL : 2 ≤ L) :
    ∃ s : Fin r → Fin (2*(L-1)), Ordered I (shifted I (rank I) s) ∧
      total I / (4*((L:ℚ)-1)) ≤ score I (shifted I (rank I) s) := by sorry

theorem single_position {n r m : ℕ} (I : Instance n r m) (h : ∀ i, lengthAt I i ≤ 1) :
    Ordered I (fun _ => 0) ∧ score I (fun _ => 0) = total I := by sorry

theorem forest_certificate {n r m : ℕ} (I : Instance n r m) (w : Fin r × Fin r → ℚ)
    (pairwise : ∀ ij ∈ rowPairs r, pairBest I ij (w ij)) (hr : 2 ≤ r)
    (F : Finset (Fin r × Fin r)) (hf : Forest F)
    (best : ∀ G, Forest G → ∑ ij ∈ G, w ij ≤ ∑ ij ∈ F, w ij) :
    (∃ t, Ordered I t ∧ ∑ ij ∈ F, w ij ≤ score I t) ∧
    (∀ t, Ordered I t → score I t ≤ ∑ ij ∈ rowPairs r, w ij) ∧
    2 * (∑ ij ∈ rowPairs r, w ij) ≤ r * (∑ ij ∈ F, w ij) ∧
    (∀ (a : ℕ) (cover : Fin a → Finset (Fin r × Fin r)),
      (∀ j, Forest (cover j)) → (∀ ij ∈ rowPairs r, 0 < w ij → ∃ j, ij ∈ cover j) →
      ∑ ij ∈ rowPairs r, w ij ≤ a * (∑ ij ∈ F, w ij)) := by sorry

theorem raw_weight_barrier (L : ℕ) (hL : 0 < L) (eps : ℝ) (heps : 0 < eps) :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ p : (Fin k × Fin k) → Fin L × Fin L,
      ∀ t : Fin k → Fin L → ℕ, (∀ i, StrictMono (t i)) →
        (randomInstanceHits p t : ℝ) ≤ (1/(L:ℝ)+eps) * (rowPairs k).card := by sorry

variable {r m q : ℕ}

theorem grid_order (A : System r m q) (t : Fin r → Fin (2*q) → ℕ) :
    Ordered A.trace (grid t) ↔ ∀ i, StrictMono (t i) := by sorry

theorem grid_score (A : System r m q) (t : Fin r → Fin (2*q) → ℕ) :
    score A.trace (grid t) = ∑ e, ∑ h, A.hit t e h := by sorry

theorem grid_total (A : System r m q) : total A.trace = (q:ℚ) * ∑ e, A.w e := by sorry

theorem block_completeness (A : System r m q) (x : Fin r → ℤ) :
    ∃ t, Ordered A.trace t ∧ score A.trace t = (q:ℚ) * A.value x := by sorry

theorem block_soundness (A : System r m q) (hq : 0 < q) (l : Labels (r*(2*q)))
    (hl : Ordered A.trace l) :
    ∃ x : Fin r → Fin (2*q), score A.trace l ≤ 4 * q * A.value (fun i => (x i).val) := by sorry

theorem transfer_gap (A : System r m q) (hq : 0 < q) (c s : ℚ) :
    ((∃ x, c ≤ A.value x) → ∃ l, Ordered A.trace l ∧ q*c ≤ score A.trace l) ∧
    ((∀ x, A.value x ≤ s) → ∀ l, Ordered A.trace l → score A.trace l ≤ 4*q*s) := by sorry

theorem block_compatible (A : System r m q)
    (h : ∀ e f, A.u e = A.u f → A.v e = A.v f → A.a e = A.a f ∧ A.b e = A.b f) :
    Compatible A.trace := by sorry

theorem mode_loss {D : Type} [Fintype D] [DecidableEq D] (mass : D → ℚ) (hn : ∀ d, 0 ≤ mass d)
    (mode : D) (hm : ∀ d, mass d ≤ mass mode) (z : D) :
    2*mass z - (∑ d, mass d) ≤ if z = mode then mass mode else 0 := by sorry

theorem gap_separation (A : System r m q) (hq : 0 < q) (c s ρ : ℚ)
    (hρ : 0 < ρ) (gap' : 4*s < ρ*c) (l : Labels (r*(2*q))) (hl : Ordered A.trace l)
    (apx : ∀ t, Ordered A.trace t → ρ * score A.trace t ≤ score A.trace l) :
    ((∃ x, c ≤ A.value x) → 4*q*s < score A.trace l) ∧
    ((∀ x, A.value x ≤ s) → score A.trace l ≤ 4*q*s) := by sorry

end TraceDistortionChallenge
