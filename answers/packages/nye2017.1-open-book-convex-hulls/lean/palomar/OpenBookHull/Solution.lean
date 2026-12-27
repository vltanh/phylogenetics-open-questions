import Mathlib

noncomputable section

namespace OpenBookHullChallenge

-- BEGIN SHARED DEFINITIONS
abbrev Vec (d : ℕ) := Fin d → ℝ
abbrev Chart (d : ℕ) := Vec d × ℝ

/-- The finite binary convex-combination closure of a set. -/
inductive Hull {E : Type*} [instAddCommGroupE : AddCommGroup E] [instModuleE : Module ℝ E]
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

def foldedTarget {d : ℕ} {K : Type*} [instDecidableEqK : DecidableEq K]
    (targetPage page : K) (z : Chart d) : Chart d :=
  (z.1, if page = targetPage then z.2 else -z.2)

def bookSqDist {d : ℕ} {K : Type*} [instDecidableEqK : DecidableEq K]
    (targetPage : K) (z : Chart d) (page : K) (p : Chart d) : ℝ :=
  sqDist (foldedTarget targetPage page z) p

/-- A finite network of positive affine updates and positive original seeds.
Types of vertices, labelled edges, and seeds are kept separate; parallel edges
are permitted. Finiteness assumptions are imposed by individual theorems. -/
structure AffineNetwork (V E I : Type*) where
  src : E → V
  dst : E → V
  slope : E → ℝ
  offset : E → ℝ
  seedVertex : I → V
  seedValue : I → ℝ
  slope_pos : ∀ e, 0 < slope e
  offset_pos : ∀ e, 0 < offset e
  seed_pos : ∀ i, 0 < seedValue i

def affineEval {V E I : Type*} (G : AffineNetwork V E I) (e : E) (x : ℝ) : ℝ :=
  G.slope e * x + G.offset e

/-- Exact number of edge updates; a seed has length zero. -/
inductive AffineWalk {V E I : Type*} (G : AffineNetwork V E I) : ℕ → V → ℝ → Prop
  | seed (i : I) : AffineWalk G 0 (G.seedVertex i) (G.seedValue i)
  | step (e : E) {n : ℕ} {x : ℝ}
      (h : AffineWalk G n (G.src e) x) :
      AffineWalk G (n + 1) (G.dst e) (affineEval G e x)

def affineValues {V E I : Type*} (G : AffineNetwork V E I) (v : V) : Set ℝ :=
  {x | ∃ n, AffineWalk G n v x}

def affineInf {V E I : Type*} (G : AffineNetwork V E I) (v : V) : ℝ :=
  sInf (affineValues G v)

def affineCandidates {V E I : Type*} (G : AffineNetwork V E I) (v : V) : Set ℝ :=
  {x | ∃ i, G.seedVertex i = v ∧ x = G.seedValue i} ∪
  {x | ∃ e, G.dst e = v ∧ x = affineEval G e (affineInf G (G.src e))}

def affineSeedTight {V E I : Type*} (G : AffineNetwork V E I) (v : V) : Prop :=
  ∃ i, G.seedVertex i = v ∧ G.seedValue i = affineInf G v

/-- Local geometric input: a nonincreasing two-step reciprocal update is
already dominated by an original-pair crossing seed at its target. -/
def TwoStepSeedAbsorption {V E I : Type*} (G : AffineNetwork V E I) : Prop :=
  ∀ e f, G.dst e = G.src f → ∀ x, 0 < x →
    affineEval G f (affineEval G e x) ≤ x →
    ∃ i, G.seedVertex i = G.dst f ∧
      G.seedValue i ≤ affineEval G f (affineEval G e x)

/-- On at most two active rays, every two-edge return has an original-pair
fixed seed, and its value is between the entry value and that seed. -/
def TwoStepReturnSeeds {V E I : Type*} (G : AffineNetwork V E I) : Prop :=
  ∀ e f, G.dst e = G.src f → ∃ i,
    G.seedVertex i = G.dst f ∧ G.dst f = G.src e ∧
    ∀ x, min x (G.seedValue i) ≤ affineEval G f (affineEval G e x) ∧
      affineEval G f (affineEval G e x) ≤ max x (G.seedValue i)

def affineRank {V : Type*} [instFintypeV : Fintype V] (x : V → ℝ) (v : V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun w => x w < x v)).card

def affineBoundedValues {V E I : Type*} (G : AffineNetwork V E I)
    (rounds : ℕ) (v : V) : Set ℝ :=
  {x | ∃ n, n ≤ rounds ∧ AffineWalk G n v x}
-- END SHARED DEFINITIONS

section ReplayHull

section OrdinaryHull
variable {E : Type*} [instAddCommGroupE : AddCommGroup E] [instModuleE : Module ℝ E] {S T : Set E}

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
  field_simp [ne_of_gt hq] <;> ring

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
  · simpa only [cross_lift _ _ hqr] using! hx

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
  · simpa only [cross_lift _ _ hpr] using! hx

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
  change (p.2 / (p.2 + q.2)) • (q.1 - p.1) + p.1 ∈ Q at h
  have heq : cross p q = (p.2 / (p.2 + q.2)) • (q.1 - p.1) + p.1 := by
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
  refine affineSpan_induction (p := fun x => lift x ∈ affineSpan ℝ (pageHull A j)) hx ?_ ?_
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
    refine affineSpan_induction (p := fun p => p.1 ∈ affineSpan ℝ (projections A)) hp ?_ ?_
    · intro p hp
      exact page_projection_mem_affine j hp
    · intro c u v w hu hv hw
      exact (affineSpan ℝ (projections A)).smul_vsub_vadd_mem c hu hv hw
  · intro hp
    have hpa : lift p.1 ∈ affineSpan ℝ (pageHull A j) :=
      affine_lift_into_page j (by simpa [spine_affineSpan_eq hA T] using hp)
    have haa : lift a.1 ∈ affineSpan ℝ (pageHull A j) :=
      affine_lift_into_page j (by
        rw [spine_affineSpan_eq hA T]
        exact subset_affineSpan ℝ _ ⟨j, a, ha, rfl⟩)
    have ha' : a ∈ affineSpan ℝ (pageHull A j) :=
      subset_affineSpan ℝ _ (Hull.point (Or.inl ha))
    have h := (affineSpan ℝ (pageHull A j)).smul_vsub_vadd_mem
      (p.2 / a.2) ha' haa hpa
    change (p.2 / a.2) • (a - lift a.1) + lift p.1 ∈ affineSpan ℝ (pageHull A j) at h
    have heq : (p.2 / a.2) • (a - lift a.1) + lift p.1 = p := by
      apply Prod.ext
      · ext i
        change p.2 / a.2 * (a.1 i - a.1 i) + p.1 i = p.1 i
        ring
      · change p.2 / a.2 * (a.2 - 0) + 0 = p.2
        field_simp [ne_of_gt har] <;> ring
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

theorem global_certificate_sound {K : Type*} [instDecidableEqK : DecidableEq K]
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
      simpa only [heq] using! hp
    exact (hbest j ⟨p, hp⟩).trans (projection_certificate_sound _ _ (hc j ⟨p, hp⟩) hp')

end ReplayProjection

section ReplayOrthant

/-- Unfolding two right-angle cells gives a positive affine reciprocal map. -/
theorem reciprocal_boundary_update (c d r : ℝ) (hc : 0 < c) (hd : 0 < d)
    (hr : 0 < r) :
    (d * r / (c + r))⁻¹ = (c / d) * r⁻¹ + 1 / d := by
  field_simp [ne_of_gt hc, ne_of_gt hd, ne_of_gt hr, ne_of_gt (add_pos hc hr)]
  <;> ring

theorem two_step_affine_formula (c d c' d' x : ℝ) (hd : 0 < d) (hc' : 0 < c') :
    (d' / c') * ((c / d) * x + 1 / d) + 1 / c' =
      (c * d' / (d * c')) * x + (d + d') / (d * c') := by
  field_simp [ne_of_gt hd, ne_of_gt hc']
  <;> ring

/-- A nonincreasing positive affine step has a positive attracting fixed point
below its output. No limiting argument is used in this inequality. -/
theorem affine_fixed_le_of_nonincrease (a b x : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) (h : a * x + b ≤ x) :
    a < 1 ∧ b / (1 - a) ≤ a * x + b := by
  have ha1 : a < 1 := by
    by_contra hnot
    have hax : x ≤ a * x := by nlinarith
    linarith
  refine ⟨ha1, (div_le_iff₀ (sub_pos.mpr ha1)).2 ?_⟩
  have hprod := mul_nonneg (le_of_lt ha) (sub_nonneg.mpr h)
  nlinarith

/-- Both possible original-pair crossing formulas dominate a nonincreasing
composition. Which formula is present is decided by the triangle-free link. -/
theorem two_step_crossing_dominates (c d c' d' x : ℝ)
    (hc : 0 < c) (hd : 0 < d) (hc' : 0 < c') (hd' : 0 < d') (hx : 0 < x)
    (h : (c * d' / (d * c')) * x + (d + d') / (d * c') ≤ x) :
    c * d' < d * c' ∧
    (d + d') / (d * c' - c * d') ≤
      (c * d' / (d * c')) * x + (d + d') / (d * c') ∧
    (d + d') / (c * d' + d * c') ≤
      (c * d' / (d * c')) * x + (d + d') / (d * c') := by
  have hden : 0 < d * c' := mul_pos hd hc'
  have ha : 0 < c * d' / (d * c') := div_pos (mul_pos hc hd') hden
  have hb : 0 < (d + d') / (d * c') := div_pos (add_pos hd hd') hden
  obtain ⟨ha1, hfix⟩ := affine_fixed_le_of_nonincrease _ _ x ha hb hx h
  have hcross : c * d' < d * c' := (div_lt_one hden).mp ha1
  have hminus : 0 < d * c' - c * d' := sub_pos.mpr hcross
  have hidentity : ((d + d') / (d * c')) / (1 - c * d' / (d * c')) =
      (d + d') / (d * c' - c * d') := by
    field_simp [ne_of_gt hden, ne_of_gt hminus, ne_of_gt (sub_pos.mpr ha1)]
    <;> ring
  rw [hidentity] at hfix
  refine ⟨hcross, hfix, le_trans ?_ hfix⟩
  have hplus : 0 < c * d' + d * c' := add_pos (mul_pos hc hd') hden
  apply (div_le_div_iff₀ hplus hminus).2
  have hprod := mul_nonneg (le_of_lt (add_pos hd hd'))
    (le_of_lt (mul_pos hc hd'))
  nlinarith

/-- A contracting return lies between its input and its fixed seed. This
handles both inner and outer extrema when only two rays are occupied. -/
theorem affine_return_between_seed (a b x : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    min x (b / (1 - a)) ≤ a * x + b ∧
      a * x + b ≤ max x (b / (1 - a)) := by
  let s := b / (1 - a)
  have hs : (1 - a) * s = b := by
    dsimp [s]
    field_simp [ne_of_gt (sub_pos.mpr ha1)]
    <;> ring
  by_cases hxs : x ≤ s
  · rw [min_eq_left hxs, max_eq_right hxs]
    have h₁ := mul_nonneg (le_of_lt ha) (sub_nonneg.mpr hxs)
    have h₂ := mul_nonneg (le_of_lt (sub_pos.mpr ha1)) (sub_nonneg.mpr hxs)
    constructor <;> change _ ≤ _ <;> nlinarith
  · have hsx : s ≤ x := le_of_not_ge hxs
    rw [min_eq_right hsx, max_eq_left hsx]
    have h₁ := mul_nonneg (le_of_lt ha) (sub_nonneg.mpr hsx)
    have h₂ := mul_nonneg (le_of_lt (sub_pos.mpr ha1)) (sub_nonneg.mpr hsx)
    constructor <;> change _ ≤ _ <;> nlinarith

variable {V E I : Type*} (G : AffineNetwork V E I)

lemma affine_walk_pos {n : ℕ} {v : V} {x : ℝ} (h : AffineWalk G n v x) : 0 < x := by
  induction h with
  | seed i => exact G.seed_pos i
  | step e h ih => exact add_pos (mul_pos (G.slope_pos e) ih) (G.offset_pos e)

lemma affine_walk_cases {n : ℕ} {v : V} {x : ℝ} (h : AffineWalk G n v x) :
    (∃ i, n = 0 ∧ v = G.seedVertex i ∧ x = G.seedValue i) ∨
    (∃ e k y, n = k + 1 ∧ v = G.dst e ∧ x = affineEval G e y ∧
      AffineWalk G k (G.src e) y) := by
  cases h with
  | seed i => exact Or.inl ⟨i, rfl, rfl, rfl⟩
  | step e h => exact Or.inr ⟨e, _, _, rfl, rfl, rfl, h⟩

/-- In a two-ray return network, every walk is bounded on both sides by
attained seed-or-one-step values at its final vertex. This supplies both
inner and outer endpoint attainment in the origin-absent geometric case. -/
theorem affine_two_ray_extreme_domination (hreturn : TwoStepReturnSeeds G)
    {n : ℕ} {v : V} {x : ℝ} (hwalk : AffineWalk G n v x) :
    (∃ k y, k ≤ 1 ∧ AffineWalk G k v y ∧ y ≤ x) ∧
    (∃ k y, k ≤ 1 ∧ AffineWalk G k v y ∧ x ≤ y) := by
  have H : ∀ n : ℕ, ∀ v x, AffineWalk G n v x →
      (∃ k y, k ≤ 1 ∧ AffineWalk G k v y ∧ y ≤ x) ∧
      (∃ k y, k ≤ 1 ∧ AffineWalk G k v y ∧ x ≤ y) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro v x hw
      by_cases hn : n ≤ 1
      · exact ⟨⟨n, x, hn, hw, le_rfl⟩, ⟨n, x, hn, hw, le_rfl⟩⟩
      · rcases affine_walk_cases G hw with hs | ⟨f, k, y, hn₁, hv, hx, hpre⟩
        · obtain ⟨i, hi, hvi, hxi⟩ := hs
          omega
        · rcases affine_walk_cases G hpre with hs | ⟨e, l, z, hn₂, hsrc, hy, hprefix⟩
          · obtain ⟨i, hi, hvi, hxi⟩ := hs
            omega
          · obtain ⟨i, hseed, hback, hbetween⟩ := hreturn e f hsrc.symm
            have hl : l < n := by omega
            obtain ⟨⟨a, lo, ha, hlo, hlole⟩, ⟨b, up, hb, hup, hleup⟩⟩ :=
              ih l hl (G.src e) z hprefix
            have hvertex : v = G.src e := hv.trans hback
            have houtput : x = affineEval G f (affineEval G e z) := by rw [hx, hy]
            have hs : AffineWalk G 0 v (G.seedValue i) := by
              simpa [hseed, ← hv] using (AffineWalk.seed (G := G) i)
            obtain ⟨hmin, hmax⟩ := hbetween z
            rw [← houtput] at hmin hmax
            constructor
            · rcases min_le_iff.mp hmin with hzx | hsx
              · exact ⟨a, lo, ha, hvertex.symm ▸ hlo, le_trans hlole hzx⟩
              · exact ⟨0, G.seedValue i, by omega, hs, hsx⟩
            · rcases le_max_iff.mp hmax with hxz | hxs
              · exact ⟨b, up, hb, hvertex.symm ▸ hup, le_trans hxz hleup⟩
              · exact ⟨0, G.seedValue i, by omega, hs, hxs⟩
  exact H n v x hwalk

lemma affine_values_bdd (v : V) : BddBelow (affineValues G v) := by
  refine ⟨0, ?_⟩
  rintro x ⟨n, hx⟩
  exact le_of_lt (affine_walk_pos G hx)

lemma affine_inf_nonneg (hne : ∀ v, (affineValues G v).Nonempty) (v : V) :
    0 ≤ affineInf G v := by
  apply le_csInf (hne v)
  rintro x ⟨n, hx⟩
  exact le_of_lt (affine_walk_pos G hx)

lemma affine_inf_le_walk {n : ℕ} {v : V} {x : ℝ} (h : AffineWalk G n v x) :
    affineInf G v ≤ x :=
  csInf_le (affine_values_bdd G v) ⟨n, h⟩

/-- Finite seed/edge inequalities plus an attaining walk certify exact outer
reciprocal endpoints independently of the relaxation implementation. -/
theorem affine_attained_certificate_sound (z : V → ℝ)
    (hseed : ∀ i, z (G.seedVertex i) ≤ G.seedValue i)
    (hedge : ∀ e, z (G.dst e) ≤ affineEval G e (z (G.src e)))
    (hwitness : ∀ v, ∃ n, AffineWalk G n v (z v)) (v : V) :
    affineInf G v = z v := by
  have hbound : ∀ n v x, AffineWalk G n v x → z v ≤ x := by
    intro n v x h
    induction h with
    | seed i => exact hseed i
    | step e h ih =>
      apply le_trans (hedge e)
      exact add_le_add_left (mul_le_mul_of_nonneg_left ih
        (le_of_lt (G.slope_pos e))) _
  obtain ⟨n, hn⟩ := hwitness v
  apply le_antisymm (affine_inf_le_walk G hn)
  apply le_csInf (s := affineValues G v) ⟨z v, n, hn⟩
  rintro y ⟨m, hy⟩
  exact hbound m v y hy

lemma affine_inf_le_seed (i : I) : affineInf G (G.seedVertex i) ≤ G.seedValue i :=
  affine_inf_le_walk G (AffineWalk.seed i)

lemma affine_inf_le_update (hne : ∀ v, (affineValues G v).Nonempty) (e : E) :
    affineInf G (G.dst e) ≤ affineEval G e (affineInf G (G.src e)) := by
  by_contra hnot
  have hgap : affineInf G (G.src e) <
      (affineInf G (G.dst e) - G.offset e) / G.slope e := by
    apply (lt_div_iff₀ (G.slope_pos e)).2
    dsimp [affineEval] at hnot
    nlinarith
  obtain ⟨y, ⟨n, hy⟩, hylt⟩ := exists_lt_of_csInf_lt (hne (G.src e)) hgap
  have hlo := affine_inf_le_walk G (AffineWalk.step e hy)
  have hmul := (lt_div_iff₀ (G.slope_pos e)).mp hylt
  dsimp [affineEval] at hlo
  nlinarith

lemma affine_candidates_finite [instFintypeE : Fintype E] [instFintypeI : Fintype I] (v : V) :
    (affineCandidates G v).Finite := by
  apply ((Set.finite_range G.seedValue).union
    (Set.finite_range (fun e => affineEval G e (affineInf G (G.src e))))).subset
  rintro x (⟨i, hi, hxi⟩ | ⟨e, he, hxe⟩)
  · exact Or.inl ⟨i, hxi.symm⟩
  · exact Or.inr ⟨e, hxe.symm⟩

lemma affine_candidates_nonempty (hne : ∀ v, (affineValues G v).Nonempty) (v : V) :
    (affineCandidates G v).Nonempty := by
  obtain ⟨x, n, hx⟩ := hne v
  cases hx with
  | seed i => exact ⟨G.seedValue i, Or.inl ⟨i, rfl, rfl⟩⟩
  | step e h => exact ⟨affineEval G e (affineInf G (G.src e)),
      Or.inr ⟨e, rfl, rfl⟩⟩

/-- Bellman's finite minimum is proved from the inductively defined walk set;
it is not supplied as an optimizer assumption. -/
theorem affine_bellman_minimum [instFintypeE : Fintype E] [instFintypeI : Fintype I]
    (hne : ∀ v, (affineValues G v).Nonempty) (v : V) :
    affineInf G v ∈ affineCandidates G v ∧
      ∀ y ∈ affineCandidates G v, affineInf G v ≤ y := by
  have hbelow : ∀ y ∈ affineCandidates G v, affineInf G v ≤ y := by
    rintro y (⟨i, hi, rfl⟩ | ⟨e, he, rfl⟩)
    · simpa [hi] using affine_inf_le_seed G i
    · simpa [he] using affine_inf_le_update G hne e
  obtain ⟨m, hm, hmin⟩ := Set.exists_min_image (affineCandidates G v) id
    (affine_candidates_finite G v) (affine_candidates_nonempty G hne v)
  have hmle : m ≤ affineInf G v := by
    apply le_csInf (hne v)
    rintro y ⟨n, hy⟩
    cases hy with
    | seed i => exact hmin _ (Or.inl ⟨i, rfl, rfl⟩)
    | @step e n x h =>
      have hfirst := hmin _ (Or.inr ⟨e, rfl, rfl⟩)
      have hsource := affine_inf_le_walk G h
      have hmono : affineEval G e (affineInf G (G.src e)) ≤ affineEval G e x := by
        dsimp [affineEval]
        exact add_le_add_left (mul_le_mul_of_nonneg_left hsource
          (le_of_lt (G.slope_pos e))) _
      exact le_trans hfirst hmono
  have heq : m = affineInf G v := le_antisymm hmle (hbelow m hm)
  exact ⟨heq ▸ hm, hbelow⟩

lemma affine_inf_pos [instFintypeE : Fintype E] [instFintypeI : Fintype I]
    (hne : ∀ v, (affineValues G v).Nonempty) (v : V) : 0 < affineInf G v := by
  rcases (affine_bellman_minimum G hne v).1 with
    ⟨i, hi, heq⟩ | ⟨e, he, heq⟩
  · rw [heq]
    exact G.seed_pos i
  · rw [heq]
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (le_of_lt (G.slope_pos e)) (affine_inf_nonneg G hne (G.src e)))
      (G.offset_pos e)

lemma affine_bellman_predecessor [instFintypeE : Fintype E] [instFintypeI : Fintype I]
    (hne : ∀ v, (affineValues G v).Nonempty) (v : V)
    (hnot : ¬ affineSeedTight G v) :
    ∃ e, G.dst e = v ∧ affineEval G e (affineInf G (G.src e)) = affineInf G v := by
  rcases (affine_bellman_minimum G hne v).1 with
    ⟨i, hi, heq⟩ | ⟨e, he, heq⟩
  · exact (hnot ⟨i, hi, heq.symm⟩).elim
  · exact ⟨e, he, heq.symm⟩

/-- The novel cycle obstruction: two tight predecessor steps at an unseeded
vertex strictly decrease the positive infimum. -/
theorem affine_two_step_rank_descent [instFintypeE : Fintype E] [instFintypeI : Fintype I]
    (hne : ∀ v, (affineValues G v).Nonempty) (habs : TwoStepSeedAbsorption G)
    (v : V) (hnot : ¬ affineSeedTight G v) (e f : E)
    (he : G.dst e = v) (hf : G.dst f = G.src e)
    (heq : affineEval G e (affineInf G (G.src e)) = affineInf G v)
    (hfq : affineEval G f (affineInf G (G.src f)) = affineInf G (G.src e)) :
    affineInf G (G.src f) < affineInf G v := by
  by_contra hnotlt
  have hcomp : affineEval G e (affineEval G f (affineInf G (G.src f))) ≤
      affineInf G (G.src f) := by
    rw [hfq, heq]
    exact le_of_not_gt hnotlt
  obtain ⟨i, hi, hival⟩ := habs f e hf _ (affine_inf_pos G hne _) hcomp
  have hiv : G.seedVertex i = v := hi.trans he
  rw [hfq, heq] at hival
  have hlow : affineInf G v ≤ G.seedValue i := by
    simpa [hiv] using affine_inf_le_seed G i
  exact hnot ⟨i, hiv, le_antisymm hival hlow⟩

lemma affine_rank_strict [instFintypeV : Fintype V] (x : V → ℝ) {u v : V} (h : x u < x v) :
    affineRank x u < affineRank x v := by
  classical
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro w hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      lt_trans (Finset.mem_filter.mp hw).2 h⟩
  · intro heq
    have hu : u ∈ Finset.univ.filter (fun w => x w < x v) := by simp [h]
    rw [← heq] at hu
    simpa using hu

lemma affine_rank_lt_card [instFintypeV : Fintype V] (x : V → ℝ) (v : V) :
    affineRank x v < Fintype.card V := by
  classical
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro heq
  have hv : v ∈ Finset.univ.filter (fun w => x w < x v) := by rw [heq]; simp
  simpa using hv

/-- Strong induction on the number of strictly smaller infima constructs a
finite exact minimizer. Each induction step appends two actual network edges. -/
theorem affine_minimum_attained_rank [instFintypeV : Fintype V] [instFintypeE : Fintype E] [instFintypeI : Fintype I]
    (hne : ∀ v, (affineValues G v).Nonempty) (habs : TwoStepSeedAbsorption G) (v : V) :
    ∃ n, n ≤ 2 * affineRank (affineInf G) v + 1 ∧
      AffineWalk G n v (affineInf G v) := by
  classical
  have H : ∀ r : ℕ, ∀ v : V, affineRank (affineInf G) v = r →
      ∃ n, n ≤ 2 * affineRank (affineInf G) v + 1 ∧
        AffineWalk G n v (affineInf G v) := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro v hv
      by_cases ht : affineSeedTight G v
      · obtain ⟨i, hi, hix⟩ := ht
        refine ⟨0, by omega, ?_⟩
        simpa [hi, hix] using (AffineWalk.seed (G := G) i)
      · obtain ⟨e, he, heq⟩ := affine_bellman_predecessor G hne v ht
        by_cases hu : affineSeedTight G (G.src e)
        · obtain ⟨i, hi, hix⟩ := hu
          have hs : AffineWalk G 0 (G.src e) (affineInf G (G.src e)) := by
            simpa [hi, hix] using (AffineWalk.seed (G := G) i)
          refine ⟨1, by omega, ?_⟩
          simpa [he, heq] using AffineWalk.step e hs
        · obtain ⟨f, hf, hfq⟩ := affine_bellman_predecessor G hne (G.src e) hu
          have hd := affine_two_step_rank_descent G hne habs v ht e f he hf heq hfq
          have hrank := affine_rank_strict (affineInf G) hd
          have hr : affineRank (affineInf G) (G.src f) < r := by omega
          obtain ⟨n, hn, hw⟩ := ih _ hr (G.src f) rfl
          have hfirst : AffineWalk G (n + 1) (G.src e) (affineInf G (G.src e)) := by
            simpa [hf, hfq] using AffineWalk.step f hw
          refine ⟨n + 2, by omega, ?_⟩
          simpa [he, heq, Nat.add_assoc] using AffineWalk.step e hfirst
  exact H _ v rfl

/-- Every reachable reciprocal minimum is achieved after fewer than 2|V|
updates. This is the finite bound used by the manuscript and reference solver. -/
theorem affine_finite_stabilization [instFintypeV : Fintype V] [instFintypeE : Fintype E] [instFintypeI : Fintype I]
    (hne : ∀ v, (affineValues G v).Nonempty) (habs : TwoStepSeedAbsorption G) (v : V) :
    ∃ n, n < 2 * Fintype.card V ∧ AffineWalk G n v (affineInf G v) ∧
      ∀ m y, AffineWalk G m v y → affineInf G v ≤ y := by
  obtain ⟨n, hn, hw⟩ := affine_minimum_attained_rank G hne habs v
  have hr := affine_rank_lt_card (affineInf G) v
  exact ⟨n, by omega, hw, fun m y hy => affine_inf_le_walk G hy⟩

/-- The actual finite-horizon minimum equals the unrestricted infimum at every
round at or beyond 2|V|; later geodesic updates cannot improve any outer endpoint. -/
theorem affine_round_minimum_stable [instFintypeV : Fintype V] [instFintypeE : Fintype E] [instFintypeI : Fintype I]
    (hne : ∀ v, (affineValues G v).Nonempty) (habs : TwoStepSeedAbsorption G)
    (rounds : ℕ) (hrounds : 2 * Fintype.card V ≤ rounds) (v : V) :
    sInf (affineBoundedValues G rounds v) = affineInf G v := by
  obtain ⟨n, hn, hw, hleast⟩ := affine_finite_stabilization G hne habs v
  have hmem : affineInf G v ∈ affineBoundedValues G rounds v := ⟨n, by omega, hw⟩
  have hlower : ∀ y ∈ affineBoundedValues G rounds v, affineInf G v ≤ y := by
    rintro y ⟨m, hm, hy⟩
    exact hleast m y hy
  exact le_antisymm (csInf_le ⟨affineInf G v, hlower⟩ hmem)
    (le_csInf ⟨affineInf G v, hmem⟩ hlower)

end ReplayOrthant


end OpenBookHullChallenge
end
