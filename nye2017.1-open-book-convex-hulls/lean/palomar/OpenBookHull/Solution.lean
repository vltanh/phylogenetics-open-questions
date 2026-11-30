import Mathlib

noncomputable section

namespace OpenBookHullChallenge

-- BEGIN SHARED DEFINITIONS
abbrev Vec (d : ℕ) := Fin d → ℝ
abbrev Chart (d : ℕ) := Vec d × ℝ

/-- The finite binary convex-combination closure of a set. -/
inductive Hull {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : Set E) : E → Prop
  | point {x : E} (hx : x ∈ S) : Hull S x
  | mix {x y : E} (hx : Hull S x) (hy : Hull S y)
      (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
      Hull S (a • x + b • y)

def cross {d : ℕ} (p q : Chart d) : Vec d :=
  fun i => (q.2 * p.1 i + p.2 * q.1 i) / (p.2 + q.2)

def lift {d : ℕ} (x : Vec d) : Chart d := (x, 0)

def Nonnegative {d : ℕ} {K : Type*} (A : K → Set (Chart d)) : Prop :=
  ∀ j p, p ∈ A j → 0 ≤ p.2

def spineSeeds {d : ℕ} {K : Type*} (A : K → Set (Chart d)) : Set (Vec d) :=
  {x | ∃ j, lift x ∈ A j} ∪
  {x | ∃ i j p q, i ≠ j ∧ p ∈ A i ∧ q ∈ A j ∧
    0 < p.2 ∧ 0 < q.2 ∧ x = cross p q}

def spineHull {d : ℕ} {K : Type*} (A : K → Set (Chart d)) : Set (Vec d) :=
  {x | Hull (spineSeeds A) x}

def pageSeeds {d : ℕ} {K : Type*} (A : K → Set (Chart d)) (j : K) :
    Set (Chart d) := A j ∪ lift '' spineHull A

def pageHull {d : ℕ} {K : Type*} (A : K → Set (Chart d)) (j : K) :
    Set (Chart d) := {p | Hull (pageSeeds A j) p}

def finitePageSeeds {d : ℕ} {K : Type*} (A : K → Set (Chart d)) (j : K) :
    Set (Chart d) := A j ∪ lift '' spineSeeds A

structure BookConvex {d : ℕ} {K : Type*} (Q : K → Set (Chart d)) : Prop where
  nonnegative : Nonnegative Q
  convex_page : ∀ j, Convex ℝ (Q j)
  spine : ∀ i j x, lift x ∈ Q i → lift x ∈ Q j
  crossing : ∀ i j p q, i ≠ j → p ∈ Q i → q ∈ Q j →
    0 < p.2 → 0 < q.2 → lift (cross p q) ∈ Q i

/-- The intersection of all geodesically convex page families containing A. -/
def bookHull {d : ℕ} {K : Type*} (A : K → Set (Chart d)) (j : K) :
    Set (Chart d) :=
  {p | ∀ Q : K → Set (Chart d), BookConvex Q → (∀ i, A i ⊆ Q i) → p ∈ Q j}

def projections {d : ℕ} {K : Type*} (A : K → Set (Chart d)) : Set (Vec d) :=
  {x | ∃ j p, p ∈ A j ∧ x = p.1}

def dataFibres {n k d : ℕ} (page : Fin n → Fin k)
    (x : Fin n → Vec d) (r : Fin n → ℝ) (j : Fin k) : Set (Chart d) :=
  {p | ∃ a, page a = j ∧ p = (x a, r a)}

structure ThreePages {d : ℕ} {K : Type*} (A : K → Set (Chart d)) where
  i : K
  j : K
  k : K
  p : Chart d
  q : Chart d
  r : Chart d
  pq : i ≠ j
  pr : i ≠ k
  qr : j ≠ k
  hp : p ∈ A i
  hq : q ∈ A j
  hr : r ∈ A k
  pos_p : 0 < p.2
  pos_q : 0 < q.2
  pos_r : 0 < r.2

def dot {d : ℕ} (p q : Chart d) : ℝ :=
  (∑ i : Fin d, p.1 i * q.1 i) + p.2 * q.2

def sqDist {d : ℕ} (p q : Chart d) : ℝ :=
  (∑ i : Fin d, (p.1 i - q.1 i)^2) + (p.2 - q.2)^2

def ProjectionCertificate {d : ℕ} (S : Set (Chart d)) (z y : Chart d) : Prop :=
  Hull S y ∧ ∀ v ∈ S, 0 ≤ dot (y - z) (v - y)

def foldedTarget {d : ℕ} {K : Type*} [DecidableEq K]
    (targetPage page : K) (z : Chart d) : Chart d :=
  (z.1, if page = targetPage then z.2 else -z.2)

def bookSqDist {d : ℕ} {K : Type*} [DecidableEq K]
    (targetPage : K) (z : Chart d) (page : K) (p : Chart d) : ℝ :=
  sqDist (foldedTarget targetPage page z) p
-- END SHARED DEFINITIONS

section ReplayHull

section OrdinaryHull
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {S T : Set E}

theorem hull_convex : Convex ℝ {x | Hull S x} := by
  intro x hx y hy a b ha hb hab
  exact Hull.mix hx hy a b ha hb hab

theorem hull_min (hST : S ⊆ T) (hT : Convex ℝ T) :
    {x | Hull S x} ⊆ T := by
  intro x hx
  induction hx with
  | point hx => exact hST hx
  | @mix x y hx hy a b ha hb hab ihx ihy => exact hT ihx ihy ha hb hab

theorem hull_eq_convexHull (S : Set E) :
    {x | Hull S x} = convexHull ℝ S := by
  apply Set.Subset.antisymm
  · exact hull_min (subset_convexHull ℝ S) (convex_convexHull ℝ S)
  · exact convexHull_min (fun _ hx => Hull.point hx) hull_convex

theorem hull_mono (hST : S ⊆ T) : {x | Hull S x} ⊆ {x | Hull T x} :=
  hull_min (fun _ hx => Hull.point (hST hx)) hull_convex

end OrdinaryHull

variable {d : ℕ} {K : Type*} {A : K → Set (Chart d)}

theorem cross_symm (p q : Chart d) : cross p q = cross q p := by
  ext i
  simp only [cross]
  congr 1 <;> ring

theorem cross_lift (x : Vec d) (q : Chart d) (hq : 0 < q.2) :
    cross (lift x) q = x := by
  ext i
  dsimp [cross, lift]
  field_simp [ne_of_gt hq]

theorem lift_fst_of_snd_eq_zero (p : Chart d) (hz : p.2 = 0) : lift p.1 = p := by
  apply Prod.ext
  · rfl
  · exact hz.symm

/-- The linear-fractional map defined by a crossing preserves convex combinations
after an explicit reweighting. The fixed endpoint has positive radius. -/
theorem cross_mix (p q w : Chart d) (a b : ℝ)
    (hp : 0 ≤ p.2) (hq : 0 ≤ q.2) (hw : 0 < w.2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ∃ a' b' : ℝ, 0 ≤ a' ∧ 0 ≤ b' ∧ a' + b' = 1 ∧
      cross (a • p + b • q) w = a' • cross p w + b' • cross q w := by
  let D := a * p.2 + b * q.2 + w.2
  have hD : 0 < D := add_pos_of_nonneg_of_pos
    (add_nonneg (mul_nonneg ha hp) (mul_nonneg hb hq)) hw
  have hpw : p.2 + w.2 ≠ 0 := ne_of_gt (add_pos_of_nonneg_of_pos hp hw)
  have hqw : q.2 + w.2 ≠ 0 := ne_of_gt (add_pos_of_nonneg_of_pos hq hw)
  refine ⟨a * (p.2 + w.2) / D, b * (q.2 + w.2) / D,
    div_nonneg (mul_nonneg ha (add_nonneg hp hw.le)) hD.le,
    div_nonneg (mul_nonneg hb (add_nonneg hq hw.le)) hD.le, ?_, ?_⟩
  · rw [← add_div]
    apply (div_eq_one_iff_eq (ne_of_gt hD)).2
    dsimp [D]
    nlinarith
  · ext i
    change (w.2 * (a * p.1 i + b * q.1 i) +
        (a * p.2 + b * q.2) * w.1 i) / D =
      a * (p.2 + w.2) / D * ((w.2 * p.1 i + p.2 * w.1 i) / (p.2 + w.2)) +
      b * (q.2 + w.2) / D * ((w.2 * q.1 i + q.2 * w.1 i) / (q.2 + w.2))
    field_simp [ne_of_gt hD, hpw, hqw]
    ring

theorem hull_nonnegative {S : Set (Chart d)}
    (hS : ∀ p ∈ S, 0 ≤ p.2) {p : Chart d} (hp : Hull S p) : 0 ≤ p.2 := by
  induction hp with
  | point hp => exact hS _ hp
  | @mix p q hp hq a b ha hb hab ihp ihq =>
      change 0 ≤ a * p.2 + b * q.2
      exact add_nonneg (mul_nonneg ha ihp) (mul_nonneg hb ihq)

theorem cross_hull_left {S : Set (Chart d)} {G : Set (Vec d)} (w : Chart d)
    (hw : 0 < w.2) (hS : ∀ p ∈ S, 0 ≤ p.2)
    (hbase : ∀ p ∈ S, Hull G (cross p w)) {p : Chart d} (hp : Hull S p) :
    Hull G (cross p w) := by
  induction hp with
  | point hp => exact hbase _ hp
  | @mix p q hp hq a b ha hb hab ihp ihq =>
      obtain ⟨a', b', ha', hb', hab', heq⟩ := cross_mix p q w a b
        (hull_nonnegative hS hp) (hull_nonnegative hS hq) hw ha hb hab
      rw [heq]
      exact Hull.mix ihp ihq a' b' ha' hb' hab'

theorem pageSeeds_nonnegative (hA : Nonnegative A) (j : K) :
    ∀ p ∈ pageSeeds A j, 0 ≤ p.2 := by
  intro p hp
  rcases hp with hp | ⟨x, hx, rfl⟩
  · exact hA j p hp
  · exact le_rfl

theorem pageHull_nonnegative (hA : Nonnegative A) : Nonnegative (pageHull A) := by
  intro j p hp
  exact hull_nonnegative (pageSeeds_nonnegative hA j) hp

theorem original_spine_mem (j : K) (x : Vec d) (hx : lift x ∈ A j) :
    x ∈ spineHull A := Hull.point (Or.inl ⟨j, hx⟩)

theorem original_cross_mem (i j : K) (p q : Chart d) (hij : i ≠ j)
    (hp : p ∈ A i) (hq : q ∈ A j) (hpr : 0 < p.2) (hqr : 0 < q.2) :
    cross p q ∈ spineHull A :=
  Hull.point (Or.inr ⟨i, j, p, q, hij, hp, hq, hpr, hqr, rfl⟩)

theorem spine_mem_page (j : K) {x : Vec d} (hx : x ∈ spineHull A) :
    lift x ∈ pageHull A j := Hull.point (Or.inr ⟨x, hx, rfl⟩)

/-- A convex hull of nonnegative points has no new zero-height point except
convex combinations of its original zero-height points. -/
theorem zero_slice (hA : Nonnegative A) (j : K) {p : Chart d}
    (hp : p ∈ pageHull A j) (hz : p.2 = 0) : p.1 ∈ spineHull A := by
  revert hz
  induction hp with
  | @point p hp =>
      intro hz
      rcases hp with hp | ⟨x, hx, rfl⟩
      · exact original_spine_mem j p.1 (by rw [lift_fst_of_snd_eq_zero p hz]; exact hp)
      · exact hx
  | @mix p q hp hq a b ha hb hab ihp ihq =>
      intro hz
      have hpr := hull_nonnegative (pageSeeds_nonnegative hA j) hp
      have hqr := hull_nonnegative (pageSeeds_nonnegative hA j) hq
      change a * p.2 + b * q.2 = 0 at hz
      by_cases ha0 : a = 0
      · have hb1 : b = 1 := by linarith
        have hq0 : q.2 = 0 := by simpa [ha0, hb1] using hz
        simpa [ha0, hb1] using ihq hq0
      by_cases hb0 : b = 0
      · have ha1 : a = 1 := by linarith
        have hp0 : p.2 = 0 := by simpa [hb0, ha1] using hz
        simpa [hb0, ha1] using ihp hp0
      have hprod1 : a * p.2 = 0 := by nlinarith [mul_nonneg ha hpr, mul_nonneg hb hqr]
      have hprod2 : b * q.2 = 0 := by nlinarith [mul_nonneg ha hpr, mul_nonneg hb hqr]
      have hp0 := (mul_eq_zero.mp hprod1).resolve_left ha0
      have hq0 := (mul_eq_zero.mp hprod2).resolve_left hb0
      exact Hull.mix (ihp hp0) (ihq hq0) a b ha hb hab

theorem spine_slice_iff (hA : Nonnegative A) (j : K) (x : Vec d) :
    lift x ∈ pageHull A j ↔ x ∈ spineHull A :=
  ⟨fun hx => zero_slice hA j hx rfl, spine_mem_page j⟩

theorem unoccupied_page_eq (hA : Nonnegative A) (j : K)
    (hj : ∀ p ∈ A j, p.2 = 0) : pageHull A j = lift '' spineHull A := by
  apply Set.Subset.antisymm
  · intro p hp
    have hz : p.2 = 0 := by
      induction hp with
      | @point p hp =>
          rcases hp with hp | ⟨x, hx, rfl⟩
          · exact hj p hp
          · rfl
      | @mix p q hp hq a b ha hb hab ihp ihq =>
          change a * p.2 + b * q.2 = 0
          rw [ihp, ihq]
          ring
    exact ⟨p.1, zero_slice hA j hp hz, lift_fst_of_snd_eq_zero p hz⟩
  · rintro p ⟨x, hx, rfl⟩
    exact spine_mem_page j hx

theorem cross_page_original (hA : Nonnegative A) (i j : K) (hij : i ≠ j)
    (q : Chart d) (hq : q ∈ A j) (hqr : 0 < q.2) {p : Chart d}
    (hp : p ∈ pageHull A i) : cross p q ∈ spineHull A := by
  apply cross_hull_left q hqr (pageSeeds_nonnegative hA i) ?_ hp
  intro p hp
  rcases hp with hp | ⟨x, hx, rfl⟩
  · by_cases hz : p.2 = 0
    · have heq : p = lift p.1 := (lift_fst_of_snd_eq_zero p hz).symm
      rw [heq, cross_lift _ _ hqr]
      exact original_spine_mem i p.1 (by simpa [← heq] using hp)
    · have hpr : 0 < p.2 := by
        rcases lt_or_eq_of_le (hA i p hp) with h | h
        · exact h
        · exact False.elim (hz h.symm)
      exact original_cross_mem i j p q hij hp hq hpr hqr
  · simpa only [cross_lift _ _ hqr] using hx

theorem cross_pages (hA : Nonnegative A) (i j : K) (hij : i ≠ j)
    (p q : Chart d) (hp : p ∈ pageHull A i) (hq : q ∈ pageHull A j)
    (hpr : 0 < p.2) (hqr : 0 < q.2) : cross p q ∈ spineHull A := by
  rw [cross_symm p q]
  apply cross_hull_left p hpr (pageSeeds_nonnegative hA j) ?_ hq
  intro q hq
  rcases hq with hq | ⟨x, hx, rfl⟩
  · by_cases hz : q.2 = 0
    · have heq : q = lift q.1 := (lift_fst_of_snd_eq_zero q hz).symm
      rw [heq, cross_lift _ _ hpr]
      exact original_spine_mem j q.1 (by simpa [← heq] using hq)
    · have hqr' : 0 < q.2 := by
        rcases lt_or_eq_of_le (hA j q hq) with h | h
        · exact h
        · exact False.elim (hz h.symm)
      rw [cross_symm q p]
      exact cross_page_original hA i j hij q hq hqr' hp
  · simpa only [cross_lift _ _ hpr] using hx

theorem pageHull_bookConvex (hA : Nonnegative A) : BookConvex (pageHull A) where
  nonnegative := pageHull_nonnegative hA
  convex_page _ := hull_convex
  spine i j x hx := spine_mem_page j ((spine_slice_iff hA i x).1 hx)
  crossing i j p q hij hp hq hpr hqr :=
    spine_mem_page i (cross_pages hA i j hij p q hp hq hpr hqr)

theorem spineHull_min {Q : K → Set (Chart d)} (hQ : BookConvex Q)
    (hAQ : ∀ i, A i ⊆ Q i) (j : K) {x : Vec d} (hx : x ∈ spineHull A) :
    lift x ∈ Q j := by
  induction hx with
  | @point x hx =>
      rcases hx with ⟨i, hi⟩ | ⟨i, k, p, q, hik, hp, hq, hpr, hqr, rfl⟩
      · exact hQ.spine i j _ (hAQ i hi)
      · exact hQ.spine i j _ (hQ.crossing i k p q hik (hAQ i hp) (hAQ k hq) hpr hqr)
  | @mix x y hx hy a b ha hb hab ihx ihy =>
      have h := hQ.convex_page j ihx ihy ha hb hab
      simpa [lift] using h

theorem pageHull_min {Q : K → Set (Chart d)} (hQ : BookConvex Q)
    (hAQ : ∀ i, A i ⊆ Q i) (j : K) : pageHull A j ⊆ Q j := by
  apply hull_min ?_ (hQ.convex_page j)
  intro p hp
  rcases hp with hp | ⟨x, hx, rfl⟩
  · exact hAQ j hp
  · exact spineHull_min hQ hAQ j hx

/-- Exact characterization, without taking a topological closure. -/
theorem bookHull_eq_pageHull (hA : Nonnegative A) (j : K) :
    bookHull A j = pageHull A j := by
  apply Set.Subset.antisymm
  · intro p hp
    exact hp (pageHull A) (pageHull_bookConvex hA)
      (fun _ _ ha => Hull.point (Or.inl ha))
  · intro p hp Q hQ hAQ
    exact pageHull_min hQ hAQ j hp

/-- The spine convexification may be flattened, leaving only finitely many
original spine points and cross-page pair crossings for finite input. -/
theorem pageHull_finite_generators (j : K) :
    pageHull A j = {p | Hull (finitePageSeeds A j) p} := by
  apply Set.Subset.antisymm
  · apply hull_min ?_ hull_convex
    intro p hp
    rcases hp with hp | ⟨x, hx, rfl⟩
    · exact Hull.point (Or.inl hp)
    · induction hx with
      | @point x hx => exact Hull.point (Or.inr ⟨x, hx, rfl⟩)
      | @mix x y hx hy a b ha hb hab ihx ihy =>
          have h := Hull.mix ihx ihy a b ha hb hab
          simpa [lift] using h
  · apply hull_mono
    intro p hp
    rcases hp with hp | ⟨x, hx, rfl⟩
    · exact Or.inl hp
    · exact Or.inr ⟨x, Hull.point hx, rfl⟩

theorem bookHull_polytope (hA : Nonnegative A) (j : K) :
    bookHull A j = convexHull ℝ (finitePageSeeds A j) := by
  rw [bookHull_eq_pageHull hA, pageHull_finite_generators, hull_eq_convexHull]

theorem bookHull_isCompact (hA : Nonnegative A) (j : K)
    (hF : (finitePageSeeds A j).Finite) : IsCompact (bookHull A j) := by
  rw [bookHull_polytope hA j]
  exact hF.isCompact_convexHull ℝ

theorem bookHull_isClosed (hA : Nonnegative A) (j : K)
    (hF : (finitePageSeeds A j).Finite) : IsClosed (bookHull A j) :=
  (bookHull_isCompact hA j hF).isClosed

theorem data_nonnegative {n k : ℕ} (page : Fin n → Fin k)
    (x : Fin n → Vec d) (r : Fin n → ℝ) (hr : ∀ a, 0 ≤ r a) :
    Nonnegative (dataFibres page x r) := by
  rintro j p ⟨a, ha, rfl⟩
  exact hr a

theorem data_spineSeeds_finite {n k : ℕ} (page : Fin n → Fin k)
    (x : Fin n → Vec d) (r : Fin n → ℝ) :
    (spineSeeds (dataFibres page x r)).Finite := by
  apply Set.Finite.union
  · apply (Set.finite_range x).subset
    rintro z ⟨j, a, ha, heq⟩
    exact ⟨a, by simpa [lift] using (congrArg Prod.fst heq).symm⟩
  · apply (Set.finite_range
      (fun ab : Fin n × Fin n => cross (x ab.1, r ab.1) (x ab.2, r ab.2))).subset
    rintro z ⟨i, j, p, q, hij, ⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, hp, hq, hz⟩
    exact ⟨(a, b), hz.symm⟩

theorem data_pageSeeds_finite {n k : ℕ} (page : Fin n → Fin k)
    (x : Fin n → Vec d) (r : Fin n → ℝ) (j : Fin k) :
    (finitePageSeeds (dataFibres page x r) j).Finite := by
  apply Set.Finite.union
  · apply (Set.finite_range (fun a => (x a, r a))).subset
    rintro p ⟨a, ha, rfl⟩
    exact ⟨a, rfl⟩
  · exact (data_spineSeeds_finite page x r).image lift

theorem finite_data_compact {n k : ℕ} (page : Fin n → Fin k)
    (x : Fin n → Vec d) (r : Fin n → ℝ) (hr : ∀ a, 0 ≤ r a) (j : Fin k) :
    IsCompact (bookHull (dataFibres page x r) j) :=
  bookHull_isCompact (data_nonnegative page x r hr) j (data_pageSeeds_finite page x r j)

theorem finite_data_closed {n k : ℕ} (page : Fin n → Fin k)
    (x : Fin n → Vec d) (r : Fin n → ℝ) (hr : ∀ a, 0 ≤ r a) (j : Fin k) :
    IsClosed (bookHull (dataFibres page x r) j) :=
  (finite_data_compact page x r hr j).isClosed

end ReplayHull

section ReplayAffine

variable {d : ℕ} {K : Type*} {A : K → Set (Chart d)}

theorem cross_mem_affine (Q : AffineSubspace ℝ (Vec d)) (p q : Chart d)
    (hp : p.1 ∈ Q) (hq : q.1 ∈ Q) (hr : p.2 + q.2 ≠ 0) : cross p q ∈ Q := by
  have h := Q.smul_vsub_vadd_mem (p.2 / (p.2 + q.2)) hq hp hp
  change p.2 / (p.2 + q.2) • (q.1 - p.1) + p.1 ∈ Q at h
  have heq : cross p q = p.2 / (p.2 + q.2) • (q.1 - p.1) + p.1 := by
    ext i
    change (q.2 * p.1 i + p.2 * q.1 i) / (p.2 + q.2) =
      p.2 / (p.2 + q.2) * (q.1 i - p.1 i) + p.1 i
    field_simp [hr]
    ring
  simpa only [heq] using h

/-- The three-crossing recovery identity, expressed in an arbitrary affine
subspace. It is valid in every spine dimension and for arbitrary positive radii. -/
theorem recover_projection (Q : AffineSubspace ℝ (Vec d)) (p q r : Chart d)
    (hp : 0 < p.2) (hq : 0 < q.2) (hr : 0 < r.2)
    (hpq : cross p q ∈ Q) (hpr : cross p r ∈ Q) (hqr : cross q r ∈ Q) :
    p.1 ∈ Q := by
  let a := (p.2 + q.2) / (2 * q.2)
  let b := (p.2 + r.2) / (2 * r.2)
  have h1 := Q.smul_vsub_vadd_mem a hpq hqr hqr
  have h2 := Q.smul_vsub_vadd_mem b hpr hqr h1
  change b • (cross p r - cross q r) +
    (a • (cross p q - cross q r) + cross q r) ∈ Q at h2
  have heq : b • (cross p r - cross q r) +
      (a • (cross p q - cross q r) + cross q r) = p.1 := by
    ext i
    change b * (cross p r i - cross q r i) +
      (a * (cross p q i - cross q r i) + cross q r i) = p.1 i
    dsimp [a, b, cross]
    field_simp [ne_of_gt hp, ne_of_gt hq, ne_of_gt hr,
      ne_of_gt (add_pos hp hq), ne_of_gt (add_pos hp hr), ne_of_gt (add_pos hq hr)]
    ring
  simpa only [heq] using h2

theorem spine_affineSpan_le :
    affineSpan ℝ (spineHull A) ≤ affineSpan ℝ (projections A) := by
  apply affineSpan_le.2
  intro x hx
  apply hull_min ?_ (affineSpan ℝ (projections A)).convex hx
  intro z hz
  rcases hz with ⟨j, hj⟩ | ⟨i, j, p, q, hij, hp, hq, hpr, hqr, rfl⟩
  · exact subset_affineSpan ℝ _ ⟨j, lift z, hj, rfl⟩
  · exact cross_mem_affine _ p q
      (subset_affineSpan ℝ _ ⟨i, p, hp, rfl⟩)
      (subset_affineSpan ℝ _ ⟨j, q, hq, rfl⟩)
      (ne_of_gt (add_pos hpr hqr))

theorem projection_mem_affine_spine (i j k : K) (p q r : Chart d)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hp : p ∈ A i) (hq : q ∈ A j) (hr : r ∈ A k)
    (hpr : 0 < p.2) (hqr : 0 < q.2) (hrr : 0 < r.2) :
    p.1 ∈ affineSpan ℝ (spineHull A) := by
  apply recover_projection _ p q r hpr hqr hrr
  · exact subset_affineSpan ℝ _ (original_cross_mem i j p q hij hp hq hpr hqr)
  · exact subset_affineSpan ℝ _ (original_cross_mem i k p r hik hp hr hpr hrr)
  · exact subset_affineSpan ℝ _ (original_cross_mem j k q r hjk hq hr hqr hrr)

/-- Three occupied pages saturate the affine span of all input projections. -/
theorem spine_affineSpan_eq (hA : Nonnegative A) (T : ThreePages A) :
    affineSpan ℝ (spineHull A) = affineSpan ℝ (projections A) := by
  apply le_antisymm spine_affineSpan_le
  apply affineSpan_le.2
  rintro x ⟨j, p, hp, rfl⟩
  by_cases hz : p.2 = 0
  · exact subset_affineSpan ℝ _ (original_spine_mem j p.1
      (by rw [lift_fst_of_snd_eq_zero p hz]; exact hp))
  have hpos : 0 < p.2 := by
    rcases lt_or_eq_of_le (hA j p hp) with h | h
    · exact h
    · exact False.elim (hz h.symm)
  by_cases hji : j = T.i
  · subst j
    exact projection_mem_affine_spine T.i T.j T.k p T.q T.r
      T.pq T.pr T.qr hp T.hq T.hr hpos T.pos_q T.pos_r
  by_cases hjj : j = T.j
  · subst j
    exact projection_mem_affine_spine T.j T.i T.k p T.p T.r
      (Ne.symm T.pq) T.qr T.pr hp T.hp T.hr hpos T.pos_p T.pos_r
  · exact projection_mem_affine_spine j T.i T.j p T.p T.q
      hji hjj T.pq hp T.hp T.hq hpos T.pos_p T.pos_q

theorem affine_lift_into_page (j : K) {x : Vec d}
    (hx : x ∈ affineSpan ℝ (spineHull A)) :
    lift x ∈ affineSpan ℝ (pageHull A j) := by
  apply affineSpan_induction hx
  · intro x hx
    exact subset_affineSpan ℝ _ (spine_mem_page j hx)
  · intro c u v w hu hv hw
    have h := (affineSpan ℝ (pageHull A j)).smul_vsub_vadd_mem c hu hv hw
    simpa [lift] using h

theorem page_projection_mem_affine (j : K) {p : Chart d} (hp : p ∈ pageHull A j) :
    p.1 ∈ affineSpan ℝ (projections A) := by
  induction hp with
  | @point p hp =>
      rcases hp with hp | ⟨x, hx, rfl⟩
      · exact subset_affineSpan ℝ _ ⟨j, p, hp, rfl⟩
      · exact spine_affineSpan_le (subset_affineSpan ℝ _ hx)
  | @mix p q hp hq a b ha hb hab ihp ihq =>
      exact (affineSpan ℝ (projections A)).convex ihp ihq ha hb hab

/-- The entire affine hull of each occupied page is a cylinder, giving the
dimension formula `affdim(projections)+1` by ordinary product linear algebra. -/
theorem page_affineSpan_iff (hA : Nonnegative A) (T : ThreePages A)
    (j : K) (a : Chart d) (ha : a ∈ A j) (har : 0 < a.2) (p : Chart d) :
    p ∈ affineSpan ℝ (pageHull A j) ↔ p.1 ∈ affineSpan ℝ (projections A) := by
  constructor
  · intro hp
    apply affineSpan_induction hp
    · intro p hp
      exact page_projection_mem_affine j hp
    · intro c u v w hu hv hw
      exact (affineSpan ℝ (projections A)).smul_vsub_vadd_mem c hu hv hw
  · intro hp
    have hpa : lift p.1 ∈ affineSpan ℝ (pageHull A j) :=
      affine_lift_into_page j (by simpa [spine_affineSpan_eq hA T] using hp)
    have haa : lift a.1 ∈ affineSpan ℝ (pageHull A j) :=
      affine_lift_into_page j (by rw [spine_affineSpan_eq hA T];
        exact subset_affineSpan ℝ _ ⟨j, a, ha, rfl⟩)
    have ha' : a ∈ affineSpan ℝ (pageHull A j) :=
      subset_affineSpan ℝ _ (Hull.point (Or.inl ha))
    have h := (affineSpan ℝ (pageHull A j)).smul_vsub_vadd_mem
      (p.2 / a.2) ha' haa hpa
    change p.2 / a.2 • (a - lift a.1) + lift p.1 ∈ affineSpan ℝ (pageHull A j) at h
    have heq : p.2 / a.2 • (a - lift a.1) + lift p.1 = p := by
      apply Prod.ext
      · ext i
        change p.2 / a.2 * (a.1 i - a.1 i) + p.1 i = p.1 i
        ring
      · change p.2 / a.2 * (a.2 - 0) + 0 = p.2
        field_simp [ne_of_gt har]
    simpa only [heq] using h

theorem page_affineSpan_product (hA : Nonnegative A) (T : ThreePages A)
    (j : K) (a : Chart d) (ha : a ∈ A j) (har : 0 < a.2) :
    affineSpan ℝ (pageHull A j) =
      (affineSpan ℝ (projections A)).prod (⊤ : AffineSubspace ℝ ℝ) := by
  ext p
  simpa using page_affineSpan_iff hA T j a ha har p

/-- The numerical dimension consequence, using the finrank of the affine
direction as the usual affine dimension of a nonempty polytope. -/
theorem page_dimension_eq (hA : Nonnegative A) (T : ThreePages A)
    (j : K) (a : Chart d) (ha : a ∈ A j) (har : 0 < a.2) :
    Module.finrank ℝ (affineSpan ℝ (pageHull A j)).direction =
      Module.finrank ℝ (affineSpan ℝ (projections A)).direction + 1 := by
  have hQ : affineSpan ℝ (projections A) ≠ ⊥ := by
    intro hbot
    have hm := subset_affineSpan ℝ (projections A) ⟨j, a, ha, rfl⟩
    simpa [hbot] using hm
  rw [page_affineSpan_product hA T j a ha har,
    AffineSubspace.direction_prod_eq hQ (by simp), AffineSubspace.direction_top]
  let V := (affineSpan ℝ (projections A)).direction
  let e : (V.prod (⊤ : Submodule ℝ ℝ)) ≃ₗ[ℝ] (V × ℝ) :=
    { toFun := fun v => (⟨v.1.1, v.2.1⟩, v.1.2)
      invFun := fun v => ⟨(v.1.1, v.2), ⟨v.1.2, by trivial⟩⟩
      left_inv := by intro v; apply Subtype.ext; rfl
      right_inv := by intro v; cases v; rfl
      map_add' := by intro v w; rfl
      map_smul' := by intro c v; rfl }
  calc
    Module.finrank ℝ (V.prod (⊤ : Submodule ℝ ℝ)) = Module.finrank ℝ (V × ℝ) := e.finrank_eq
    _ = Module.finrank ℝ V + 1 := by rw [Module.finrank_prod]; simp

end ReplayAffine

section ReplayProjection

variable {d : ℕ}

theorem dot_add_right (p q r : Chart d) : dot p (q + r) = dot p q + dot p r := by
  change (∑ i, p.1 i * (q.1 i + r.1 i)) + p.2 * (q.2 + r.2) =
    ((∑ i, p.1 i * q.1 i) + p.2 * q.2) + ((∑ i, p.1 i * r.1 i) + p.2 * r.2)
  simp only [mul_add, Finset.sum_add_distrib]
  ring

theorem dot_smul_right (p q : Chart d) (a : ℝ) : dot p (a • q) = a * dot p q := by
  have hsum : (∑ i : Fin d, p.1 i * (a * q.1 i)) = a * ∑ i : Fin d, p.1 i * q.1 i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  change (∑ i, p.1 i * (a * q.1 i)) + p.2 * (a * q.2) =
    a * ((∑ i, p.1 i * q.1 i) + p.2 * q.2)
  rw [hsum]
  ring

theorem dot_chord_mix (z y p q : Chart d) (a b : ℝ) (hab : a + b = 1) :
    dot (y - z) (a • p + b • q - y) =
      a * dot (y - z) (p - y) + b * dot (y - z) (q - y) := by
  have heq : a • (p - y) + b • (q - y) = a • p + b • q - y := by
    calc
      a • (p - y) + b • (q - y) = (a • p + b • q) - (a + b) • y := by
        rw [add_smul, smul_sub, smul_sub]
        abel
      _ = a • p + b • q - y := by rw [hab, one_smul]
  rw [← heq, dot_add_right, dot_smul_right, dot_smul_right]

theorem sqDist_nonnegative (p q : Chart d) : 0 ≤ sqDist p q :=
  add_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (sq_nonneg _)

theorem projection_identity (z y p : Chart d) :
    sqDist z p = sqDist z y + 2 * dot (y - z) (p - y) + sqDist p y := by
  have hsum : (∑ i : Fin d, (z.1 i - p.1 i)^2) =
      (∑ i : Fin d, (z.1 i - y.1 i)^2) +
      2 * (∑ i : Fin d, (y.1 i - z.1 i) * (p.1 i - y.1 i)) +
      (∑ i : Fin d, (p.1 i - y.1 i)^2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  change (∑ i, (z.1 i - p.1 i)^2) + (z.2 - p.2)^2 =
    ((∑ i, (z.1 i - y.1 i)^2) + (z.2 - y.2)^2) +
    2 * ((∑ i, (y.1 i - z.1 i) * (p.1 i - y.1 i)) + (y.2 - z.2) * (p.2 - y.2)) +
    ((∑ i, (p.1 i - y.1 i)^2) + (p.2 - y.2)^2)
  rw [hsum]
  ring

theorem support_on_hull {S : Set (Chart d)} (z y : Chart d)
    (hS : ∀ v ∈ S, 0 ≤ dot (y - z) (v - y)) {p : Chart d} (hp : Hull S p) :
    0 ≤ dot (y - z) (p - y) := by
  induction hp with
  | point hp => exact hS _ hp
  | @mix p q hp hq a b ha hb hab ihp ihq =>
      rw [dot_chord_mix z y p q a b hab]
      exact add_nonneg (mul_nonneg ha ihp) (mul_nonneg hb ihq)

/-- A feasible point with nonnegative directional derivatives at every vertex
is an exact minimizer on the entire polytope. -/
theorem projection_certificate_sound {S : Set (Chart d)} (z y : Chart d)
    (hc : ProjectionCertificate S z y) {p : Chart d} (hp : Hull S p) :
    sqDist z y ≤ sqDist z p := by
  rw [projection_identity z y p]
  have hs := support_on_hull z y hc.2 hp
  have hd := sqDist_nonnegative p y
  linarith

theorem global_certificate_sound {K : Type*} [DecidableEq K]
    {A : K → Set (Chart d)} (hA : Nonnegative A) (targetPage : K)
    (z : Chart d) (y : K → Chart d)
    (hc : ∀ j, (bookHull A j).Nonempty → ProjectionCertificate (finitePageSeeds A j)
      (foldedTarget targetPage j z) (y j)) (best : K)
    (hb : (bookHull A best).Nonempty)
    (hbest : ∀ j, (bookHull A j).Nonempty →
      bookSqDist targetPage z best (y best) ≤ bookSqDist targetPage z j (y j)) :
    y best ∈ bookHull A best ∧ ∀ j p, p ∈ bookHull A j →
      bookSqDist targetPage z best (y best) ≤ bookSqDist targetPage z j p := by
  constructor
  · rw [bookHull_eq_pageHull hA best, pageHull_finite_generators]
    exact (hc best hb).1
  · intro j p hp
    have hp' : Hull (finitePageSeeds A j) p := by
      have heq := bookHull_polytope hA j
      rw [← hull_eq_convexHull] at heq
      simpa only [heq] using hp
    exact (hbest j ⟨p, hp⟩).trans (projection_certificate_sound _ _ (hc j ⟨p, hp⟩) hp')

end ReplayProjection


end OpenBookHullChallenge
end
