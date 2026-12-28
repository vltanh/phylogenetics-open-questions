import Mathlib

noncomputable section
open scoped BigOperators
namespace CycleCFChallenge

structure Data where
  hybrid : ℕ → ℕ → ℕ → Fin 3 → ℝ
  tree : ℕ → ℕ → ℕ → ℕ → Fin 3 → ℝ

def path (z : ℕ → ℝ) (i j : ℕ) : ℝ := ∏ r ∈ Finset.Ico i j, z r

def hybridMap (g : ℝ) (z : ℕ → ℝ) (i j k : ℕ) : Fin 3 → ℝ :=
  ![g * (1 - 2 * path z i j / 3) + (1 - g) * path z j k / 3,
    g * path z i j / 3 + (1 - g) * path z j k / 3,
    g * path z i j / 3 + (1 - g) * (1 - 2 * path z j k / 3)]

def treeMap (z : ℕ → ℝ) (j k : ℕ) : Fin 3 → ℝ :=
  ![1 - 2 * path z j k / 3, path z j k / 3, path z j k / 3]

def modelData (g : ℝ) (z : ℕ → ℝ) : Data :=
  ⟨hybridMap g z, fun _i j k _l => treeMap z j k⟩

def Law (n : ℕ) (g : ℝ) (z : ℕ → ℝ) : Prop :=
  0 < g ∧ g < 1 ∧ ∀ i, i ≤ n + 1 → 0 < z i ∧ z i ≤ 1

structure Matches (n : ℕ) (D : Data) (g : ℝ) (z : ℕ → ℝ) : Prop where
  hybrid : ∀ i j k, i < j → j < k → k ≤ n + 2 →
    D.hybrid i j k = hybridMap g z i j k
  tree : ∀ i j k l, i < j → j < k → k < l → l ≤ n + 2 →
    D.tree i j k l = treeMap z j k

def left (n : ℕ) (D : Data) (i j : ℕ) : ℝ :=
  D.hybrid i j (n + 2) 0 - D.hybrid i j (n + 2) 1

def right (D : Data) (i j : ℕ) : ℝ :=
  D.hybrid 0 i j 2 - D.hybrid 0 i j 1

def ell (n : ℕ) (D : Data) (i : ℕ) : ℝ := left n D i (i + 1)
def rho (D : Data) (i : ℕ) : ℝ := right D i (i + 1)
def gap (n : ℕ) (D : Data) (i : ℕ) : ℝ := ell n D i + rho D i

/-- Every entry is a polynomial of degree at most two in raw CF coordinates. -/
structure Quadratic (n : ℕ) (D : Data) : Prop where
  hybrid_sum : ∀ i j k, i < j → j < k → k ≤ n + 2 →
    D.hybrid i j k 0 + D.hybrid i j k 1 + D.hybrid i j k 2 = 1
  hybrid_left : ∀ i j k, i < j → j < k → k ≤ n + 2 →
    D.hybrid i j k 0 - D.hybrid i j k 1 = left n D i j
  hybrid_right : ∀ i j k, i < j → j < k → k ≤ n + 2 →
    D.hybrid i j k 2 - D.hybrid i j k 1 = right D j k
  tree_sum : ∀ i j k l, i < j → j < k → k < l → l ≤ n + 2 →
    D.tree i j k l 0 + D.tree i j k l 1 + D.tree i j k l 2 = 1
  tree_equal : ∀ i j k l, i < j → j < k → k < l → l ≤ n + 2 →
    D.tree i j k l 1 = D.tree i j k l 2
  tree_gap : ∀ i j k l, i < j → j < k → k < l → l ≤ n + 2 →
    3 * D.tree i j k l 1 + left n D j k + right D j k = 1
  left_step : ∀ i j, i < j → j ≤ n →
    left n D i (j + 1) = left n D i j + ell n D j - left n D i j * gap n D j
  right_step : ∀ i j, 1 ≤ i → i + 1 < j → j ≤ n + 2 →
    right D i j = right D (i + 1) j + rho D i - right D (i + 1) j * gap n D i
  ratio : ∀ i j, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n →
    ell n D i * rho D j = ell n D j * rho D i

structure Bounds (n : ℕ) (D : Data) : Prop where
  left_endpoint : 0 ≤ ell n D 0
  right_endpoint : 0 ≤ rho D (n + 1)
  internal : ∀ i, 1 ≤ i → i ≤ n →
    0 ≤ ell n D i ∧ 0 ≤ rho D i ∧ gap n D i < 1

structure Anchor (n : ℕ) (D : Data) (p : ℕ) : Prop where
  lower : 1 ≤ p
  upper : p ≤ n
  left_pos : 0 < ell n D p
  right_pos : 0 < rho D p
  left_endpoint : gap n D p * ell n D 0 < ell n D p
  right_endpoint : gap n D p * rho D (n + 1) < rho D p

def ZeroInterior (n : ℕ) (D : Data) : Prop :=
  ∀ i, 1 ≤ i → i ≤ n → ell n D i = 0 ∧ rho D i = 0

def Collapsed (n : ℕ) (D : Data) : Prop :=
  ZeroInterior n D ∧ ell n D 0 + rho D (n + 1) < 1

def Certificate (n : ℕ) (D : Data) : Prop :=
  Quadratic n D ∧ Bounds n D ∧ ((∃ p, Anchor n D p) ∨ Collapsed n D)

def recoveredGamma (n : ℕ) (D : Data) (p : ℕ) : ℝ :=
  ell n D p / gap n D p

def recoveredEdges (n : ℕ) (D : Data) (g : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then 1 - ell n D 0 / g
  else if i = n + 1 then 1 - rho D (n + 1) / (1 - g)
  else 1 - gap n D i

def inadmissibleEdges (i : ℕ) : ℝ := if i = 0 then -1 / 5 else 9 / 10
def inadmissibleData : Data := modelData (1 / 2) inadmissibleEdges

/-- Evaluation tree for one quartet split. An edge stores its total pair count
and the number of those pairs that resolve to the requested split. -/
inductive Rule (E : Type) where
  | root
  | edge (e : E) (pairs hits : ℕ) (next : Rule E)
  | route (e : E) (left right : Rule E)

def Rule.value {E : Type} (x : E → ℝ) : Rule E → ℝ
  | .root => 1/3
  | .edge e k h t => (1-x e^k) * (h / (k : ℝ)) + x e^k * t.value x
  | .route e l r => x e * l.value x + (1-x e) * r.value x

def Rule.form {E : Type} : Rule E → MvPolynomial E ℝ
  | .root => MvPolynomial.C (1/3)
  | .edge e k h t => (1-MvPolynomial.X e^k) * MvPolynomial.C (h / (k : ℝ)) +
      MvPolynomial.X e^k * t.form
  | .route e l r => MvPolynomial.X e * l.form + (1-MvPolynomial.X e) * r.form

def column {E G : Type} (rules : G → Rule E) (term : List G) : MvPolynomial E ℝ :=
  (term.map fun g => (rules g).form).prod

def rowSet {E G J : Type} [Fintype J] (rules : G → Rule E) (terms : J → List G) :
    Finset (E →₀ ℕ) := by
  classical
  exact Finset.univ.biUnion fun j => (column rules (terms j)).support

def twoHybrid (m : ℕ) (z : ℕ → ℝ) (g s u v : ℝ) (i j : ℕ) : ℝ :=
  s * (g^2*u*path z 0 i + (1-g)^2*v*path z j m + g*(1-g)*(3-path z i j))

def mixed (M : ℕ → ℕ → ℝ) (i j k l : ℕ) : ℝ :=
  M i k + M j l - M i l - M j k

def tripleProduct (n : ℕ) (D : Data) (i j k l : ℕ) : ℝ :=
  left n D i j * (3 * D.tree i j k l 1) * right D k l

theorem model_matches (n : ℕ) (g : ℝ) (z : ℕ → ℝ) : Matches n (modelData g z) g z := by
  constructor <;> intros <;> rfl

theorem path_adjacent (z : ℕ → ℝ) (i : ℕ) : path z i (i + 1) = z i := by
  simp [path]

theorem path_step_right (z : ℕ → ℝ) {i j : ℕ} (hij : i ≤ j) :
    path z i (j + 1) = path z i j * z j :=
  Finset.prod_Ico_succ_top hij z

theorem path_step_left (z : ℕ → ℝ) {i j : ℕ} (hij : i < j) :
    path z i j = z i * path z (i + 1) j :=
  Finset.prod_eq_prod_Ico_succ_bot hij z

theorem path_bounds {n : ℕ} {g : ℝ} {z : ℕ → ℝ} (h : Law n g z)
    {i j : ℕ} (hj : j ≤ n + 2) : 0 < path z i j ∧ path z i j ≤ 1 := by
  have hz (r : ℕ) (hr : r ∈ Finset.Ico i j) : 0 < z r ∧ z r ≤ 1 := by
    have hrj := (Finset.mem_Ico.mp hr).2
    exact h.2.2 r (by omega)
  exact ⟨Finset.prod_pos (fun r hr => (hz r hr).1),
    Finset.prod_le_one₀ (fun r hr => (hz r hr).1.le) (fun r hr => (hz r hr).2)⟩

theorem hybrid_sum (g : ℝ) (z : ℕ → ℝ) (i j k : ℕ) :
    hybridMap g z i j k 0 + hybridMap g z i j k 1 + hybridMap g z i j k 2 = 1 := by
  dsimp [hybridMap]
  ring

theorem hybrid_left (g : ℝ) (z : ℕ → ℝ) (i j k : ℕ) :
    hybridMap g z i j k 0 - hybridMap g z i j k 1 = g * (1 - path z i j) := by
  dsimp [hybridMap]
  ring

theorem hybrid_right (g : ℝ) (z : ℕ → ℝ) (i j k : ℕ) :
    hybridMap g z i j k 2 - hybridMap g z i j k 1 = (1 - g) * (1 - path z j k) := by
  dsimp [hybridMap]
  ring

theorem tree_sum (z : ℕ → ℝ) (j k : ℕ) :
    treeMap z j k 0 + treeMap z j k 1 + treeMap z j k 2 = 1 := by
  dsimp [treeMap]
  ring

theorem triple_ext (u v : Fin 3 → ℝ)
    (hs : u 0 + u 1 + u 2 = v 0 + v 1 + v 2)
    (hl : u 0 - u 1 = v 0 - v 1) (hr : u 2 - u 1 = v 2 - v 1) : u = v := by
  funext a
  fin_cases a <;> dsimp <;> linarith

theorem left_of_matches {n : ℕ} {D : Data} {g : ℝ} {z : ℕ → ℝ}
    (h : Matches n D g z) {i j : ℕ} (hij : i < j) (hj : j ≤ n + 1) :
    left n D i j = g * (1 - path z i j) := by
  unfold left
  rw [h.hybrid i j (n + 2) hij (by omega) (by omega)]
  exact hybrid_left g z i j (n + 2)

theorem right_of_matches {n : ℕ} {D : Data} {g : ℝ} {z : ℕ → ℝ}
    (h : Matches n D g z) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n + 2) :
    right D i j = (1 - g) * (1 - path z i j) := by
  unfold right
  rw [h.hybrid 0 i j (by omega) hij hj]
  exact hybrid_right g z 0 i j

theorem ell_of_matches {n : ℕ} {D : Data} {g : ℝ} {z : ℕ → ℝ}
    (h : Matches n D g z) {i : ℕ} (hi : i ≤ n) :
    ell n D i = g * (1 - z i) := by
  simpa [ell, path_adjacent] using left_of_matches h (Nat.lt_succ_self i) (by omega : i + 1 ≤ n + 1)

theorem rho_of_matches {n : ℕ} {D : Data} {g : ℝ} {z : ℕ → ℝ}
    (h : Matches n D g z) {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n + 1) :
    rho D i = (1 - g) * (1 - z i) := by
  simpa [rho, path_adjacent] using right_of_matches h hi (Nat.lt_succ_self i) (by omega : i + 1 ≤ n + 2)

theorem gap_of_matches {n : ℕ} {D : Data} {g : ℝ} {z : ℕ → ℝ}
    (h : Matches n D g z) {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) :
    gap n D i = 1 - z i := by
  rw [gap, ell_of_matches h hin, rho_of_matches h hi (by omega)]
  ring

theorem quadratic_of_matches {n : ℕ} {D : Data} {g : ℝ} {z : ℕ → ℝ}
    (h : Matches n D g z) : Quadratic n D := by
  constructor
  · intro i j k hij hjk hk
    rw [h.hybrid i j k hij hjk hk]
    exact hybrid_sum g z i j k
  · intro i j k hij hjk hk
    rw [h.hybrid i j k hij hjk hk, hybrid_left, left_of_matches h hij (by omega)]
  · intro i j k hij hjk hk
    rw [h.hybrid i j k hij hjk hk, hybrid_right,
      right_of_matches h (by omega) hjk hk]
  · intro i j k l hij hjk hkl hl
    rw [h.tree i j k l hij hjk hkl hl]
    exact tree_sum z j k
  · intro i j k l hij hjk hkl hl
    rw [h.tree i j k l hij hjk hkl hl]
    rfl
  · intro i j k l hij hjk hkl hl
    rw [h.tree i j k l hij hjk hkl hl,
      left_of_matches h hjk (by omega), right_of_matches h (by omega) hjk (by omega)]
    dsimp [treeMap]
    ring
  · intro i j hij hj
    rw [left_of_matches h (by omega) (by omega), left_of_matches h hij (by omega),
      ell_of_matches h hj, gap_of_matches h (by omega) hj, path_step_right z hij.le]
    ring
  · intro i j hi hij hj
    rw [right_of_matches h hi (by omega) hj, right_of_matches h (by omega) hij hj,
      rho_of_matches h hi (by omega), gap_of_matches h hi (by omega), path_step_left z (by omega)]
    ring
  · intro i j hi hin hj hjn
    rw [ell_of_matches h hin, ell_of_matches h hjn,
      rho_of_matches h hi (by omega), rho_of_matches h hj (by omega)]
    ring

theorem endpoint_slack {n : ℕ} {D : Data} {g : ℝ} {z : ℕ → ℝ}
    (hl : Law n g z) (h : Matches n D g z) :
    ell n D 0 < g ∧ rho D (n + 1) < 1 - g := by
  rw [ell_of_matches h (Nat.zero_le n), rho_of_matches h (by omega) (by omega)]
  have h0 := mul_pos hl.1 (hl.2.2 0 (by omega)).1
  have h1 := mul_pos (sub_pos.mpr hl.2.1) (hl.2.2 (n + 1) (by omega)).1
  constructor <;> nlinarith

theorem bounds_of_matches {n : ℕ} {D : Data} {g : ℝ} {z : ℕ → ℝ}
    (hl : Law n g z) (h : Matches n D g z) : Bounds n D := by
  constructor
  · rw [ell_of_matches h (Nat.zero_le n)]
    exact mul_nonneg hl.1.le (sub_nonneg.mpr (hl.2.2 0 (by omega)).2)
  · rw [rho_of_matches h (by omega) (by omega)]
    exact mul_nonneg (sub_nonneg.mpr hl.2.1.le)
      (sub_nonneg.mpr (hl.2.2 (n + 1) (by omega)).2)
  · intro i hi hin
    rw [ell_of_matches h hin, rho_of_matches h hi (by omega), gap_of_matches h hi hin]
    have hz := hl.2.2 i (by omega)
    exact ⟨mul_nonneg hl.1.le (sub_nonneg.mpr hz.2),
      mul_nonneg (sub_nonneg.mpr hl.2.1.le) (sub_nonneg.mpr hz.2), by linarith⟩

theorem branch_of_matches {n : ℕ} {D : Data} {g : ℝ} {z : ℕ → ℝ}
    (hl : Law n g z) (h : Matches n D g z) :
    (∃ p, Anchor n D p) ∨ Collapsed n D := by
  by_cases hz : ∀ i, 1 ≤ i → i ≤ n → z i = 1
  · right
    constructor
    · intro i hi hin
      rw [ell_of_matches h hin, rho_of_matches h hi (by omega), hz i hi hin]
      simp
    · have he := endpoint_slack hl h
      linarith
  · push_neg at hz
    obtain ⟨p, hp, hpn, hpz⟩ := hz
    have hzp := hl.2.2 p (by omega)
    have hd : 0 < 1 - z p := by
      have : z p < 1 := lt_of_le_of_ne hzp.2 hpz
      linarith
    have he := endpoint_slack hl h
    left
    refine ⟨p, hp, hpn, ?_, ?_, ?_, ?_⟩
    · rw [ell_of_matches h hpn]
      exact mul_pos hl.1 hd
    · rw [rho_of_matches h hp (by omega)]
      exact mul_pos (sub_pos.mpr hl.2.1) hd
    · rw [gap_of_matches h hp hpn, ell_of_matches h hpn]
      have := mul_lt_mul_of_pos_left he.1 hd
      nlinarith
    · rw [gap_of_matches h hp hpn, rho_of_matches h hp (by omega)]
      have := mul_lt_mul_of_pos_left he.2 hd
      nlinarith

theorem certificate_of_matches {n : ℕ} {D : Data} {g : ℝ} {z : ℕ → ℝ}
    (hl : Law n g z) (h : Matches n D g z) : Certificate n D :=
  ⟨quadratic_of_matches h, bounds_of_matches hl h, branch_of_matches hl h⟩

theorem left_extension {n : ℕ} {D : Data} {g : ℝ} {z : ℕ → ℝ}
    (hq : Quadratic n D)
    (he : ∀ i, i ≤ n → ell n D i = g * (1 - z i))
    (hd : ∀ i, 1 ≤ i → i ≤ n → gap n D i = 1 - z i)
    (i j : ℕ) (hij : i < j) (hj : j ≤ n + 1) :
    left n D i j = g * (1 - path z i j) := by
  have claim : ∀ j i, i < j → j ≤ n + 1 →
      left n D i j = g * (1 - path z i j) := by
    intro j
    induction j with
    | zero => intro i hi; omega
    | succ j ih =>
        intro i hi hj
        by_cases heq : i = j
        · subst i
          simpa [ell, path_adjacent] using he j (by omega)
        · have hij : i < j := by omega
          rw [hq.left_step i j hij (by omega), ih i hij (by omega),
            he j (by omega), hd j (by omega) (by omega), path_step_right z hij.le]
          ring
  exact claim j i hij hj

theorem right_extension {n : ℕ} {D : Data} {g : ℝ} {z : ℕ → ℝ}
    (hq : Quadratic n D)
    (he : ∀ i, 1 ≤ i → i ≤ n + 1 → rho D i = (1 - g) * (1 - z i))
    (hd : ∀ i, 1 ≤ i → i ≤ n → gap n D i = 1 - z i)
    (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n + 2) :
    right D i j = (1 - g) * (1 - path z i j) := by
  have claim : ∀ d i j, j - i = d → 1 ≤ i → i < j → j ≤ n + 2 →
      right D i j = (1 - g) * (1 - path z i j) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
        intro i j hdif hi hij hj
        by_cases heq : j = i + 1
        · subst j
          simpa [rho, path_adjacent] using he i hi (by omega)
        · have hs : i + 1 < j := by omega
          have hh := ih (j - (i + 1)) (by omega) (i + 1) j rfl (by omega) hs hj
          rw [hq.right_step i j hi hs hj, hh, he i hi (by omega),
            hd i hi (by omega), path_step_left z hij]
          ring
  exact claim (j - i) i j rfl hi hij hj

theorem matches_of_edge_factors {n : ℕ} {D : Data} {g : ℝ} {z : ℕ → ℝ}
    (hq : Quadratic n D)
    (he : ∀ i, i ≤ n → ell n D i = g * (1 - z i))
    (hr : ∀ i, 1 ≤ i → i ≤ n + 1 → rho D i = (1 - g) * (1 - z i))
    (hd : ∀ i, 1 ≤ i → i ≤ n → gap n D i = 1 - z i) :
    Matches n D g z := by
  constructor
  · intro i j k hij hjk hk
    apply triple_ext
    · rw [hq.hybrid_sum i j k hij hjk hk, hybrid_sum]
    · rw [hq.hybrid_left i j k hij hjk hk, hybrid_left]
      exact left_extension hq he hd i j hij (by omega)
    · rw [hq.hybrid_right i j k hij hjk hk, hybrid_right]
      exact right_extension hq hr hd j k (by omega) hjk hk
  · intro i j k l hij hjk hkl hl
    have hs := hq.tree_sum i j k l hij hjk hkl hl
    have heq := hq.tree_equal i j k l hij hjk hkl hl
    have hg := hq.tree_gap i j k l hij hjk hkl hl
    rw [left_extension hq he hd j k hjk (by omega),
      right_extension hq hr hd j k (by omega) hjk (by omega)] at hg
    have hm : D.tree i j k l 1 = path z j k / 3 := by nlinarith [hg]
    funext a
    fin_cases a <;> dsimp [treeMap] <;> linarith

theorem anchor_gamma_domain {n : ℕ} {D : Data} {p : ℕ} (ha : Anchor n D p) :
    0 < recoveredGamma n D p ∧ recoveredGamma n D p < 1 ∧
      ell n D 0 < recoveredGamma n D p ∧
      rho D (n + 1) < 1 - recoveredGamma n D p := by
  have hd : 0 < gap n D p := by unfold gap; linarith [ha.left_pos, ha.right_pos]
  have hdn := ne_of_gt hd
  have hcomp : 1 - recoveredGamma n D p = rho D p / gap n D p := by
    unfold recoveredGamma
    field_simp [hdn]
    unfold gap
    ring
  refine ⟨div_pos ha.left_pos hd, ?_, ?_, ?_⟩
  · unfold recoveredGamma
    apply (div_lt_one hd).2
    unfold gap
    linarith [ha.right_pos]
  · unfold recoveredGamma
    apply (lt_div_iff₀ hd).2
    simpa [mul_comm] using ha.left_endpoint
  · rw [hcomp]
    apply (lt_div_iff₀ hd).2
    simpa [mul_comm] using ha.right_endpoint

theorem anchor_balance {n : ℕ} {D : Data} {p : ℕ}
    (hq : Quadratic n D) (ha : Anchor n D p) (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
    ell n D i = recoveredGamma n D p * gap n D i ∧
      rho D i = (1 - recoveredGamma n D p) * gap n D i := by
  have hd : gap n D p ≠ 0 := by
    have : 0 < gap n D p := by unfold gap; linarith [ha.left_pos, ha.right_pos]
    exact ne_of_gt this
  have hm := hq.ratio i p hi hin ha.lower ha.upper
  have hl : ell n D i = recoveredGamma n D p * gap n D i := by
    unfold recoveredGamma
    field_simp [hd]
    unfold gap
    nlinarith [hm]
  refine ⟨hl, ?_⟩
  unfold gap at hl ⊢
  nlinarith

theorem recovered_law {n : ℕ} {D : Data} {g : ℝ}
    (hb : Bounds n D) (hg : 0 < g) (hg1 : g < 1)
    (ha : ell n D 0 < g) (hc : rho D (n + 1) < 1 - g) :
    Law n g (recoveredEdges n D g) := by
  refine ⟨hg, hg1, ?_⟩
  intro i hin
  by_cases hi0 : i = 0
  · subst i
    simp only [recoveredEdges, if_pos rfl, ↓reduceIte]
    have hlt := (div_lt_one hg).2 ha
    have hnon := div_nonneg hb.left_endpoint hg.le
    constructor <;> linarith
  · by_cases hil : i = n + 1
    · subst i
      simp only [recoveredEdges, if_neg (by omega : n + 1 ≠ 0), if_pos rfl, ↓reduceIte]
      have hp : 0 < 1 - g := by linarith
      have hlt := (div_lt_one hp).2 hc
      have hnon := div_nonneg hb.right_endpoint hp.le
      constructor <;> linarith
    · simp only [recoveredEdges, if_neg hi0, if_neg hil]
      have hb' := hb.internal i (by omega) (by omega)
      unfold gap at *
      constructor <;> linarith

theorem recovered_matches {n : ℕ} {D : Data} {g : ℝ}
    (hq : Quadratic n D) (hg : g ≠ 0) (hg1 : 1 - g ≠ 0)
    (hbal : ∀ i, 1 ≤ i → i ≤ n →
      ell n D i = g * gap n D i ∧ rho D i = (1 - g) * gap n D i) :
    Matches n D g (recoveredEdges n D g) := by
  have he : ∀ i, i ≤ n → ell n D i = g * (1 - recoveredEdges n D g i) := by
    intro i hin
    by_cases hi0 : i = 0
    · subst i
      simp only [recoveredEdges, if_pos rfl, ↓reduceIte]
      field_simp [hg] <;> ring
    · simp only [recoveredEdges, if_neg hi0, if_neg (by omega : i ≠ n + 1)]
      have hh := (hbal i (by omega) hin).1
      nlinarith
  have hr : ∀ i, 1 ≤ i → i ≤ n + 1 →
      rho D i = (1 - g) * (1 - recoveredEdges n D g i) := by
    intro i hi hin
    by_cases hil : i = n + 1
    · subst i
      simp only [recoveredEdges, if_neg (by omega : n + 1 ≠ 0), if_pos rfl, ↓reduceIte]
      field_simp [hg1] <;> ring
    · simp only [recoveredEdges, if_neg (by omega : i ≠ 0), if_neg hil]
      have hh := (hbal i hi (by omega)).2
      nlinarith
  have hd : ∀ i, 1 ≤ i → i ≤ n → gap n D i = 1 - recoveredEdges n D g i := by
    intro i hi hin
    rw [gap, he i hin, hr i hi (by omega)]
    ring
  exact matches_of_edge_factors hq he hr hd

theorem anchored_reconstruction {n : ℕ} {D : Data} {p : ℕ}
    (hq : Quadratic n D) (hb : Bounds n D) (ha : Anchor n D p) :
    Law n (recoveredGamma n D p) (recoveredEdges n D (recoveredGamma n D p)) ∧
      Matches n D (recoveredGamma n D p) (recoveredEdges n D (recoveredGamma n D p)) := by
  obtain ⟨hg, hg1, he, hr⟩ := anchor_gamma_domain ha
  exact ⟨recovered_law hb hg hg1 he hr,
    recovered_matches hq (ne_of_gt hg) (ne_of_gt (sub_pos.mpr hg1)) (anchor_balance hq ha)⟩

theorem collapsed_reconstruction {n : ℕ} {D : Data} {g : ℝ}
    (hq : Quadratic n D) (hb : Bounds n D) (hz : ZeroInterior n D)
    (hlo : ell n D 0 < g) (hhi : g < 1 - rho D (n + 1)) :
    Law n g (recoveredEdges n D g) ∧ Matches n D g (recoveredEdges n D g) := by
  have hg : 0 < g := lt_of_le_of_lt hb.left_endpoint hlo
  have hg1 : g < 1 := by linarith [hb.right_endpoint]
  have hr : rho D (n + 1) < 1 - g := by linarith
  refine ⟨recovered_law hb hg hg1 hlo hr,
    recovered_matches hq (ne_of_gt hg) (ne_of_gt (sub_pos.mpr hg1)) ?_⟩
  intro i hi hin
  obtain ⟨he, hr⟩ := hz i hi hin
  simp [gap, he, hr]

theorem complete_certificate {n : ℕ} {D : Data} (h : Certificate n D) :
    ∃ g z, Law n g z ∧ Matches n D g z := by
  obtain ⟨hq, hb, ha | hc⟩ := h
  · obtain ⟨p, hp⟩ := ha
    exact ⟨recoveredGamma n D p, recoveredEdges n D (recoveredGamma n D p),
      anchored_reconstruction hq hb hp⟩
  · let g : ℝ := (ell n D 0 + (1 - rho D (n + 1))) / 2
    have hlo : ell n D 0 < g := by dsimp [g]; linarith [hc.2]
    have hhi : g < 1 - rho D (n + 1) := by dsimp [g]; linarith [hc.2]
    exact ⟨g, recoveredEdges n D g, collapsed_reconstruction hq hb hc.1 hlo hhi⟩

/-- Exact stochastic image, including every zero-length path-edge stratum. -/
theorem realizable_iff_certificate (n : ℕ) (D : Data) :
    (∃ g z, Law n g z ∧ Matches n D g z) ↔ Certificate n D := by
  constructor
  · rintro ⟨g, z, hl, hm⟩
    exact certificate_of_matches hl hm
  · exact complete_certificate

theorem gamma_inverse {n : ℕ} {D : Data} {g : ℝ} {z : ℕ → ℝ} {p : ℕ}
    (h : Matches n D g z) (ha : Anchor n D p) : recoveredGamma n D p = g := by
  have hd : gap n D p ≠ 0 := by
    have : 0 < gap n D p := by unfold gap; linarith [ha.left_pos, ha.right_pos]
    exact ne_of_gt this
  unfold recoveredGamma
  apply (div_eq_iff hd).2
  rw [ell_of_matches h ha.upper, gap_of_matches h ha.lower ha.upper]

theorem edge_inverse {n : ℕ} {D : Data} {g : ℝ} {z : ℕ → ℝ}
    (hl : Law n g z) (h : Matches n D g z) (i : ℕ) (hin : i ≤ n + 1) :
    recoveredEdges n D g i = z i := by
  have hg : g ≠ 0 := ne_of_gt hl.1
  have hg1 : 1 - g ≠ 0 := ne_of_gt (sub_pos.mpr hl.2.1)
  by_cases hi0 : i = 0
  · subst i
    simp only [recoveredEdges, if_pos rfl, ↓reduceIte]
    rw [ell_of_matches h (Nat.zero_le n)]
    field_simp [hg] <;> ring
  · by_cases hil : i = n + 1
    · subst i
      simp only [recoveredEdges, if_neg (by omega : n + 1 ≠ 0), if_pos rfl, ↓reduceIte]
      rw [rho_of_matches h (by omega) (by omega)]
      field_simp [hg1] <;> ring
    · simp only [recoveredEdges, if_neg hi0, if_neg hil]
      rw [gap_of_matches h (by omega) (by omega)]
      ring

theorem anchored_parameters_unique {n : ℕ} {D : Data} {p : ℕ}
    {g₁ g₂ : ℝ} {z₁ z₂ : ℕ → ℝ} (ha : Anchor n D p)
    (hl₁ : Law n g₁ z₁) (h₁ : Matches n D g₁ z₁)
    (hl₂ : Law n g₂ z₂) (h₂ : Matches n D g₂ z₂) :
    g₁ = g₂ ∧ ∀ i, i ≤ n + 1 → z₁ i = z₂ i := by
  have hg : g₁ = g₂ := (gamma_inverse h₁ ha).symm.trans (gamma_inverse h₂ ha)
  refine ⟨hg, ?_⟩
  intro i hin
  rw [← edge_inverse hl₁ h₁ i hin, ← edge_inverse hl₂ h₂ i hin, hg]

/-- Parameters of any law on the collapsed stratum. -/
theorem collapsed_fiber_necessary {n : ℕ} {D : Data} {g : ℝ} {z : ℕ → ℝ}
    (hl : Law n g z) (h : Matches n D g z) (hz : ZeroInterior n D) :
    ell n D 0 < g ∧ g < 1 - rho D (n + 1) ∧
      (∀ i, i ≤ n + 1 → z i = recoveredEdges n D g i) ∧
      (∀ i, 1 ≤ i → i ≤ n → z i = 1) := by
  have he := endpoint_slack hl h
  refine ⟨he.1, by linarith [he.2], ?_, ?_⟩
  · intro i hin
    exact (edge_inverse hl h i hin).symm
  · intro i hi hin
    obtain ⟨hel, her⟩ := hz i hi hin
    have hd := gap_of_matches h hi hin
    rw [gap, hel, her] at hd
    linarith

theorem pivot_independence {n : ℕ} {D : Data} {p q : ℕ}
    (hq : Quadratic n D) (hb : Bounds n D) (hp : Anchor n D p) (hqa : Anchor n D q) :
    recoveredGamma n D p = recoveredGamma n D q := by
  have hm := (anchored_reconstruction hq hb hp).2
  exact (gamma_inverse hm hqa).symm

theorem collapsed_interval_nonempty {n : ℕ} {D : Data} (hc : Collapsed n D) :
    ∃ g : ℝ, ell n D 0 < g ∧ g < 1 - rho D (n + 1) := by
  refine ⟨(ell n D 0 + (1 - rho D (n + 1))) / 2, ?_, ?_⟩ <;> linarith [hc.2]

theorem collapsed_two_distinct_parameters {n : ℕ} {D : Data}
    (hq : Quadratic n D) (hb : Bounds n D) (hc : Collapsed n D) :
    ∃ g₁ g₂ z₁ z₂, g₁ < g₂ ∧ Law n g₁ z₁ ∧ Matches n D g₁ z₁ ∧
      Law n g₂ z₂ ∧ Matches n D g₂ z₂ := by
  let a := ell n D 0
  let b := 1 - rho D (n + 1)
  have hab : a < b := by dsimp [a, b]; linarith [hc.2]
  let g₁ := (2 * a + b) / 3
  let g₂ := (a + 2 * b) / 3
  have h₁ : a < g₁ ∧ g₁ < b := by dsimp [g₁]; constructor <;> linarith
  have h₂ : a < g₂ ∧ g₂ < b := by dsimp [g₂]; constructor <;> linarith
  obtain ⟨hl₁, hm₁⟩ := collapsed_reconstruction hq hb hc.1 h₁.1 h₁.2
  obtain ⟨hl₂, hm₂⟩ := collapsed_reconstruction hq hb hc.1 h₂.1 h₂.2
  refine ⟨g₁, g₂, recoveredEdges n D g₁, recoveredEdges n D g₂, ?_, hl₁, hm₁, hl₂, hm₂⟩
  dsimp [g₁, g₂]
  linarith

theorem inequalities_are_essential :
    Quadratic 1 inadmissibleData ∧ ¬ ∃ g z, Law 1 g z ∧ Matches 1 inadmissibleData g z := by
  have hm : Matches 1 inadmissibleData (1 / 2) inadmissibleEdges := model_matches 1 _ _
  have he0 : ell 1 inadmissibleData 0 = 3 / 5 := by
    rw [ell_of_matches hm (by omega : 0 ≤ 1)]
    norm_num [inadmissibleEdges]
  have he1 : ell 1 inadmissibleData 1 = 1 / 20 := by
    rw [ell_of_matches hm (by omega : 1 ≤ 1)]
    norm_num [inadmissibleEdges]
  have hr1 : rho inadmissibleData 1 = 1 / 20 := by
    rw [rho_of_matches hm (by omega : 1 ≤ 1) (by omega : 1 ≤ 1 + 1)]
    norm_num [inadmissibleEdges]
  refine ⟨quadratic_of_matches hm, ?_⟩
  intro hf
  have hc := (realizable_iff_certificate 1 inadmissibleData).mp hf
  rcases hc.2.2 with ⟨p, hp⟩ | hz
  · have hpl := hp.lower
    have hpu := hp.upper
    have hpeq : p = 1 := by omega
    subst p
    have hh := hp.left_endpoint
    rw [gap, he1, hr1, he0] at hh
    norm_num at hh
  · have hh := (hz.1 1 (by omega) (by omega)).1
    rw [he1] at hh
    norm_num at hh

theorem inadmissible_data_positive :
    (∀ i j k, i < j → j < k → k ≤ 3 → ∀ a, 0 < inadmissibleData.hybrid i j k a) ∧
    (∀ i j k l, i < j → j < k → k < l → l ≤ 3 → ∀ a,
      0 < inadmissibleData.tree i j k l a) := by
  constructor
  · intro i j k hij hjk hk a
    have hc : (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 0 ∧ j = 1 ∧ k = 3) ∨
        (i = 0 ∧ j = 2 ∧ k = 3) ∨ (i = 1 ∧ j = 2 ∧ k = 3) := by omega
    rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      fin_cases a <;>
      norm_num [inadmissibleData, modelData, hybridMap, path, inadmissibleEdges,
        Finset.prod_Ico_succ_top, Finset.prod_range_succ]
  · intro i j k l hij hjk hkl hl a
    have hi : i = 0 := by omega
    have hj : j = 1 := by omega
    have hk : k = 2 := by omega
    have hl' : l = 3 := by omega
    subst i; subst j; subst k; subst l
    fin_cases a <;>
      norm_num [inadmissibleData, modelData, treeMap, path, inadmissibleEdges,
        Finset.prod_Ico_succ_top, Finset.prod_range_succ]

theorem rule_polynomial {E : Type} (t : Rule E) (x : E → ℝ) :
    MvPolynomial.eval x t.form = t.value x := by
  induction t with
  | root => simp [Rule.form, Rule.value]
  | edge e k h t ih => simp [Rule.form, Rule.value, ih]
  | route e l r il ir => simp [Rule.form, Rule.value, il, ir]

theorem invariant_kernel {E G J : Type} [Fintype J] (rules : G → Rule E)
    (terms : J → List G) (c : J → ℝ) (D : E → Set ℝ)
    (hD : ∀ e, Set.Ioo 0 1 ⊆ D e) :
    (∀ x : E → ℝ, (∀ e, x e ∈ D e) →
      ∑ j, c j * ((terms j).map fun g => (rules g).value x).prod = 0) ↔
    ∀ a ∈ rowSet rules terms, ∑ j, c j * (column rules (terms j)).coeff a = 0 := by
  classical
  let F := ∑ j, MvPolynomial.C (c j) * column rules (terms j)
  have ev (x : E → ℝ) : MvPolynomial.eval x F =
      ∑ j, c j * ((terms j).map fun g => (rules g).value x).prod := by
    simp [F, column, map_list_prod, List.map_map, Function.comp_def, rule_polynomial]
  have eq (a : E →₀ ℕ) : F.coeff a = ∑ j, c j * (column rules (terms j)).coeff a := by
    simp only [F, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
  constructor
  · intro h a _
    have hz : F = 0 := by
      apply MvPolynomial.funext_set D (fun e => (Set.Ioo_infinite zero_lt_one).mono (hD e))
      intro x hx
      rw [ev, map_zero]
      exact h x (fun e => hx e (Set.mem_univ _))
    rw [← eq, hz]
    simp
  · intro h x _
    have hz : F = 0 := by
      apply MvPolynomial.ext
      intro a
      rw [eq]
      simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      by_cases ha : a ∈ rowSet rules terms
      · exact h a ha
      · apply Finset.sum_eq_zero
        intro j hj
        apply mul_eq_zero.mpr
        right
        by_contra he
        exact ha (Finset.mem_biUnion.mpr ⟨j, hj, MvPolynomial.mem_support_iff.mpr he⟩)
    rw [← ev, hz, map_zero]

theorem two_hybrid_formula (m : ℕ) (z : ℕ → ℝ) (g s u v : ℝ) (i j : ℕ) :
    3 * (s * (g^2*(u*path z 0 i/3) + (1-g)^2*(v*path z j m/3) +
      g*(1-g)*(1-2*path z i j/3) + (1-g)*g*(path z i j/3))) =
      twoHybrid m z g s u v i j := by
  unfold twoHybrid
  ring

theorem mixed_factor {n : ℕ} {D : Data} {z : ℕ → ℝ} {g : ℝ}
    (h : Matches n D g z) (s u v : ℝ) (i j k l : ℕ)
    (hi : i < j) (hj : j < k) (hk : k < l) (hl : l ≤ n+2) :
    mixed (twoHybrid (n+2) z g s u v) i j k l = s * tripleProduct n D i j k l := by
  have join (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
      path z a c = path z a b * path z b c := (Finset.prod_Ico_consecutive z hab hbc).symm
  unfold mixed twoHybrid tripleProduct
  rw [left_of_matches h hi (by omega), right_of_matches h (by omega) hk hl,
    h.tree i j k l hi hj hk hl, join i j k hi.le hj.le, join i j l hi.le (by omega),
    join j k l hj.le hk.le]
  dsimp [treeMap]
  ring

theorem shared_stem {I : Type} (d q : I → ℝ) (s : ℝ) (h : ∀ i, d i = s * q i) (i j : I) :
    d i * q j = d j * q i ∧ (q i ≠ 0 → d i / q i = s) := by
  rw [h i, h j]
  exact ⟨by ring, fun hi => mul_div_cancel_right₀ _ hi⟩

theorem incoming_arcs {n : ℕ} {D : Data} {z : ℕ → ℝ} {g : ℝ}
    (h : Matches n D g z) (s u v : ℝ) (j k : ℕ)
    (hj : 0 < j) (hjk : j < k) (hk : k < n+2)
    (hs : s ≠ 0) (hg : g ≠ 0) (hg' : 1-g ≠ 0)
    (ha : left n D 0 j ≠ 0) (hb : right D k (n+2) ≠ 0) :
    let M := twoHybrid (n+2) z g s u v
    ((M 0 k - M j k) / (s * left n D 0 j) - (1-g) * path z j k) / g = u ∧
    ((M j (n+2) - M j k) / (s * right D k (n+2)) - g * path z j k) / (1-g) = v := by
  have join (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
      path z a c = path z a b * path z b c := (Finset.prod_Ico_consecutive z hab hbc).symm
  have unit (i : ℕ) : path z i i = 1 := by simp [path]
  let M := twoHybrid (n+2) z g s u v
  have hl : M 0 k - M j k = (g*u+(1-g)*path z j k) * (s * left n D 0 j) := by
    unfold M twoHybrid
    rw [left_of_matches h hj (by omega), unit, join 0 j k hj.le hjk.le]
    ring
  have hr : M j (n+2) - M j k = ((1-g)*v+g*path z j k) * (s * right D k (n+2)) := by
    unfold M twoHybrid
    rw [right_of_matches h (by omega) hk le_rfl, unit, join j k (n+2) hjk.le hk.le]
    ring
  dsimp only
  rw [hl, hr, mul_div_cancel_right₀ _ (mul_ne_zero hs ha),
    mul_div_cancel_right₀ _ (mul_ne_zero hs hb), add_sub_cancel_right,
    add_sub_cancel_right, mul_div_cancel_left₀ _ hg, mul_div_cancel_left₀ _ hg']
  exact ⟨rfl, rfl⟩
end CycleCFChallenge
