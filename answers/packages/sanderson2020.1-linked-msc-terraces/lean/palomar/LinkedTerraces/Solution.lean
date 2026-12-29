import Mathlib

noncomputable section
open Set Filter
open scoped BigOperators Topology
namespace LinkedTerracesChallenge

def Positive {E : Type*} (x : E → ℝ) : Prop := ∀ e, 0 < x e
def Nonnegative {E : Type*} (x : E → ℝ) : Prop := ∀ e, 0 ≤ x e

def Binary {R E : Type*} (A : Matrix R E ℝ) : Prop :=
  ∀ i j, A i j = 0 ∨ A i j = 1

def NonnegativeMatrix {R E : Type*} (A : Matrix R E ℝ) : Prop := ∀ i j, 0 ≤ A i j

def PositiveImage {R E : Type*} [Fintype E] (A : Matrix R E ℝ) : Set (R → ℝ) :=
  {t | ∃ x, Positive x ∧ A.mulVec x = t}

def ColumnCone {R E : Type*} [Fintype E] (A : Matrix R E ℝ) : Set (R → ℝ) :=
  {t | ∃ x, Nonnegative x ∧ A.mulVec x = t}

def ConeCertificate {R E F : Type*} [Fintype E] [Fintype F]
    (A : Matrix R E ℝ) (B : Matrix R F ℝ) : Prop :=
  ∃ C : Matrix F E ℝ, ∃ D : Matrix E F ℝ,
    NonnegativeMatrix C ∧ NonnegativeMatrix D ∧ A = B * C ∧ B = A * D

def smallStep {E : Type*} [Fintype E] (x r : E → ℝ) : ℝ :=
  1 / (1 + ∑ e, r e / x e)

def zeroInvisible {R E : Type*} [Fintype R] (B : Matrix R E ℝ) (y : E → ℝ) : E → ℝ := by
  classical
  exact fun j => if ∃ i, B i j = 1 then y j else 0

def rowSupport {R E : Type*} [Fintype E] (A : Matrix R E ℝ) (i : R) : Finset E := by
  classical
  exact Finset.univ.filter (fun e => A i e = 1)

def columnSupport {R E : Type*} [Fintype R] (A : Matrix R E ℝ) (e : E) : Finset R := by
  classical
  exact Finset.univ.filter (fun i => A i e = 1)

def NestedColumns {R E : Type*} [Fintype R] (A : Matrix R E ℝ) : Prop :=
  ∀ e f, columnSupport A e ⊆ columnSupport A f ∨ columnSupport A f ⊆ columnSupport A e

def principalUpper {R E : Type*} [Fintype R] [Fintype E]
    (A : Matrix R E ℝ) (i : R) : Finset R := by
  classical
  exact Finset.univ.filter (fun j => rowSupport A i ⊆ rowSupport A j)

def mscProbability (σ : Fin 3) (t : ℝ) (k : Fin 3) : ℝ :=
  if k = σ then 1 - 2 * Real.exp (-t) / 3 else Real.exp (-t) / 3

def lawVector {R : Type*} (σ : R → Fin 3) (t : R → ℝ) : R → Fin 3 → ℝ :=
  fun i k => mscProbability (σ i) (t i) k

def ProbabilityFamily {R E : Type*} [Fintype E]
    (σ : R → Fin 3) (A : Matrix R E ℝ) : Set (R → Fin 3 → ℝ) :=
  lawVector σ '' PositiveImage A

def likelihood {R : Type*} [Fintype R] (n : R → Fin 3 → ℕ) (p : R → Fin 3 → ℝ) : ℝ :=
  ∏ i, ∏ k, (p i k)^(n i k)

def profile {R E : Type*} [Fintype R] [Fintype E]
    (n : R → Fin 3 → ℕ) (σ : R → Fin 3) (A : Matrix R E ℝ) : ℝ :=
  sSup (likelihood n '' ProbabilityFamily σ A)

def balancedFixture : Matrix (Fin 2) (Fin 2) ℝ := fun _ e => if e = 0 then 1 else 0
def orderedFixture : Matrix (Fin 2) (Fin 2) ℝ := fun i e => if e = 0 ∨ i = 1 then 1 else 0
def separationCounts : Fin 2 → Fin 3 → ℕ :=
  fun i k => if i = 0 then (if k = 0 then 0 else 1) else (if k = 0 then 2 else 0)
def orderedLengths : Fin 2 → ℝ := fun _ => Real.log 2

/-- Standard clade representation of a rooted phylogenetic tree, possibly unresolved. -/
structure Hierarchy (α : Type*) [Fintype α] [DecidableEq α] where
  clusters : Finset (Finset α)
  root_mem : Finset.univ ∈ clusters
  singleton_mem : ∀ a, {a} ∈ clusters
  laminar : ∀ C ∈ clusters, ∀ D ∈ clusters,
    C ⊆ D ∨ D ⊆ C ∨ Disjoint C D

def IsMRCA {α : Type*} [Fintype α] [DecidableEq α]
    (T : Hierarchy α) (U C : Finset α) : Prop :=
  C ∈ T.clusters ∧ U ⊆ C ∧ ∀ D ∈ T.clusters, U ⊆ D → C ⊆ D

def mrca {α : Type*} [Fintype α] [DecidableEq α]
    (T : Hierarchy α) (U : Finset α) : Finset α := by
  classical
  exact if h : ∃ C, IsMRCA T U C then Classical.choose h else ∅

def InternalEdge {α : Type*} [Fintype α] [DecidableEq α] (T : Hierarchy α) :=
  {C : Finset α // C ∈ T.clusters ∧ 2 ≤ C.card ∧ C ≠ Finset.univ}

instance {α : Type*} [Fintype α] [DecidableEq α] (T : Hierarchy α) :
    Fintype (InternalEdge T) := by unfold InternalEdge; infer_instance

def separates {α : Type*} [DecidableEq α] (C : Finset α) (a b c : α) : Prop :=
  a ∈ C ∧ b ∈ C ∧ c ∉ C

instance {α : Type*} [DecidableEq α] (C : Finset α) (a b c : α) : Decidable (separates C a b c) := by
  unfold separates
  infer_instance

def tripleIncidence {α R : Type*} [Fintype α] [DecidableEq α]
    (T : Hierarchy α) (a b c : R → α) : Matrix R (InternalEdge T) ℝ :=
  fun i e => if separates e.val (a i) (b i) (c i) then 1 else 0

/-- The internal induced-triple path is the interval between its two ancestral vertices. -/
def onTriplePath {α : Type*} [Fintype α] [DecidableEq α]
    (T : Hierarchy α) (a b c : α) (e : InternalEdge T) : Prop :=
  mrca T {a, b} ⊆ e.val ∧ e.val ⊂ mrca T {a, b, c}

instance {α : Type*} [Fintype α] [DecidableEq α] (T : Hierarchy α)
    (a b c : α) (e : InternalEdge T) : Decidable (onTriplePath T a b c e) := by
  unfold onTriplePath
  infer_instance

def triplePathLength {α : Type*} [Fintype α] [DecidableEq α]
    (T : Hierarchy α) (a b c : α) (length : InternalEdge T → ℝ) : ℝ :=
  ∑ e, if onTriplePath T a b c e then length e else 0

variable {α R E F : Type*} [Fintype α] [DecidableEq α] [Fintype R] [Fintype E] [Fintype F]

theorem binary_nonnegative {A : Matrix R E ℝ} (hA : Binary A) : NonnegativeMatrix A := by
  intro i j
  rcases hA i j with h | h <;> rw [h] <;> norm_num

theorem mulVec_nonnegative {A : Matrix R E ℝ} (hA : NonnegativeMatrix A)
    {x : E → ℝ} (hx : Nonnegative x) : Nonnegative (A.mulVec x) := by
  intro i
  exact Finset.sum_nonneg (fun j hj => mul_nonneg (hA i j) (hx j))

theorem small_step_positive {x r : E → ℝ} (hx : Positive x) (hr : Nonnegative r) :
    0 < smallStep x r ∧ ∀ i, smallStep x r * r i < x i := by
  have hs : 0 ≤ ∑ e, r e / x e :=
    Finset.sum_nonneg (fun e he => div_nonneg (hr e) (hx e).le)
  have hd : 0 < 1 + ∑ e, r e / x e := by linarith
  refine ⟨one_div_pos.2 hd, ?_⟩
  intro i
  have hle : r i / x i ≤ ∑ e, r e / x e :=
    Finset.single_le_sum (fun e he => div_nonneg (hr e) (hx e).le) (Finset.mem_univ i)
  have hmul : r i ≤ (∑ e, r e / x e) * x i := (div_le_iff₀ (hx i)).1 hle
  rw [smallStep, one_div_mul_eq_div]
  apply (div_lt_iff₀ hd).2
  nlinarith [hx i]

/-- The positive transport uses both nonnegative matrix factorizations. -/
theorem positive_transport {A : Matrix R E ℝ} {B : Matrix R F ℝ}
    {C : Matrix F E ℝ} {D : Matrix E F ℝ}
    (hC : NonnegativeMatrix C) (hD : NonnegativeMatrix D)
    (hA : A = B * C) (hB : B = A * D)
    {x : E → ℝ} (hx : Positive x) : ∃ y, Positive y ∧ B.mulVec y = A.mulVec x := by
  let oneF : F → ℝ := fun _ => 1
  let r := D.mulVec oneF
  have hr : Nonnegative r := mulVec_nonnegative hD (fun _ => by norm_num)
  let ε := smallStep x r
  obtain ⟨he, hsmall⟩ := small_step_positive hx hr
  have hz : Nonnegative (x - ε • r) := by
    intro i
    exact (sub_pos.2 (hsmall i)).le
  let y := C.mulVec (x - ε • r) + ε • oneF
  refine ⟨y, ?_, ?_⟩
  · intro j
    have hy := mulVec_nonnegative hC hz j
    change 0 < C.mulVec (x - ε • r) j + ε * 1
    dsimp [ε] at *
    linarith
  · change B.mulVec (C.mulVec (x - ε • r) + ε • oneF) = _
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, ← hA,
      Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul]
    dsimp [r]
    rw [Matrix.mulVec_mulVec, ← hB, sub_add_cancel]

theorem certificate_positive_images {A : Matrix R E ℝ} {B : Matrix R F ℝ}
    (h : ConeCertificate A B) : PositiveImage A = PositiveImage B := by
  obtain ⟨C, D, hC, hD, hA, hB⟩ := h
  ext t
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact positive_transport hC hD hA hB hx
  · rintro ⟨y, hy, rfl⟩
    exact positive_transport hD hC hB hA hy

theorem certificate_cones {A : Matrix R E ℝ} {B : Matrix R F ℝ}
    (h : ConeCertificate A B) : ColumnCone A = ColumnCone B := by
  obtain ⟨C, D, hC, hD, hA, hB⟩ := h
  ext t
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨C.mulVec x, mulVec_nonnegative hC hx, ?_⟩
    rw [Matrix.mulVec_mulVec, ← hA]
  · rintro ⟨y, hy, rfl⟩
    refine ⟨D.mulVec y, mulVec_nonnegative hD hy, ?_⟩
    rw [Matrix.mulVec_mulVec, ← hB]

theorem column_in_cone (A : Matrix R E ℝ) (j : E) :
    (fun i => A i j) ∈ ColumnCone A := by
  classical
  refine ⟨Pi.single j 1, ?_, ?_⟩
  · intro k
    simp only [Pi.single_apply]
    split_ifs <;> norm_num
  · simp [Matrix.mulVec_single, Matrix.col]
    rfl

theorem columns_factorization {A : Matrix R E ℝ} {B : Matrix R F ℝ}
    (h : ∀ j, (fun i => A i j) ∈ ColumnCone B) :
    ∃ C : Matrix F E ℝ, NonnegativeMatrix C ∧ A = B * C := by
  classical
  choose v hv he using h
  refine ⟨fun k j => v j k, (fun k j => hv j k), ?_⟩
  ext i j
  have hi := congrFun (he j) i
  exact hi.symm

theorem cones_certificate {A : Matrix R E ℝ} {B : Matrix R F ℝ}
    (h : ColumnCone A = ColumnCone B) : ConeCertificate A B := by
  have hAB : ∀ j, (fun i => A i j) ∈ ColumnCone B := by
    intro j
    rw [← h]
    exact column_in_cone A j
  have hBA : ∀ j, (fun i => B i j) ∈ ColumnCone A := by
    intro j
    rw [h]
    exact column_in_cone B j
  obtain ⟨C, hC, hA⟩ := columns_factorization hAB
  obtain ⟨D, hD, hB⟩ := columns_factorization hBA
  exact ⟨C, D, hC, hD, hA, hB⟩

theorem cones_iff_certificate (A : Matrix R E ℝ) (B : Matrix R F ℝ) :
    ColumnCone A = ColumnCone B ↔ ConeCertificate A B := by
  exact ⟨cones_certificate, certificate_cones⟩

theorem zero_invisible_preserves {B : Matrix R F ℝ} (hB : Binary B) (y : F → ℝ) :
    B.mulVec (zeroInvisible B y) = B.mulVec y := by
  classical
  ext i
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hv : ∃ r, B r j = 1
  · simp [zeroInvisible, hv]
  · have hz : B i j = 0 := (hB i j).resolve_right (fun h => hv ⟨i, h⟩)
    simp [zeroInvisible, hv, hz]

/-- Every visible coefficient is bounded by the sum of the nonnegative observations. -/
theorem zero_invisible_bounds {B : Matrix R F ℝ} (hB : Binary B)
    {y : F → ℝ} (hy : Nonnegative y) (j : F) :
    0 ≤ zeroInvisible B y j ∧ zeroInvisible B y j ≤ ∑ i, B.mulVec y i := by
  classical
  have hn := binary_nonnegative hB
  have ht := mulVec_nonnegative hn hy
  by_cases hv : ∃ i, B i j = 1
  · obtain ⟨i, hi⟩ := hv
    simp only [zeroInvisible, if_pos (show ∃ i, B i j = 1 from ⟨i, hi⟩)]
    refine ⟨hy j, le_trans ?_ (Finset.single_le_sum (fun r hr => ht r) (Finset.mem_univ i))⟩
    have hle := Finset.single_le_sum
      (fun k hk => mul_nonneg (hn i k) (hy k)) (Finset.mem_univ j)
    simpa only [Matrix.mulVec, dotProduct, hi, one_mul] using hle
  · simp only [zeroInvisible, if_neg hv]
    exact ⟨le_rfl, Finset.sum_nonneg (fun i hi => ht i)⟩

theorem continuous_mulVec (A : Matrix R E ℝ) : Continuous A.mulVec := by
  unfold Matrix.mulVec dotProduct
  fun_prop

theorem bounded_observation {A : Matrix R E ℝ} (hA : NonnegativeMatrix A)
    {x : E → ℝ} (hx : ∀ j, x j ≤ 2) :
    (∑ i, A.mulVec x i) ≤ ∑ i, ∑ j, 2 * A i j := by
  apply Finset.sum_le_sum
  intro i hi
  apply Finset.sum_le_sum
  intro j hj
  calc
    A i j * x j ≤ A i j * 2 := mul_le_mul_of_nonneg_left (hx j) (hA i j)
    _ = _ := by ring

/-- Positive-image inclusion places each source column in the target cone.
Zero target columns are masked rather than assumed absent. -/
theorem positive_inclusion_columns {A : Matrix R E ℝ} {B : Matrix R F ℝ}
    (hA : NonnegativeMatrix A) (hB : Binary B)
    (hAB : PositiveImage A ⊆ PositiveImage B) (j : E) :
    (fun i => A i j) ∈ ColumnCone B := by
  classical
  let M : ℝ := ∑ i, ∑ k, 2 * A i k
  let cube : Set (F → ℝ) := Icc (fun _ => 0) (fun _ => M)
  have hc : IsCompact cube := isCompact_Icc
  have hclosed : IsClosed (B.mulVec '' cube) := (hc.image (continuous_mulVec B)).isClosed
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  let x : ℕ → E → ℝ := fun n k => (Pi.single j (1:ℝ) : E → ℝ) k + ε n
  have hepos : ∀ n, 0 < ε n := by intro n; dsimp [ε]; positivity
  have hele : ∀ n, ε n ≤ 1 := by
    intro n
    dsimp [ε]
    apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).2
    simp
  have hxpos : ∀ n, Positive (x n) := by
    intro n k
    dsimp [x]
    have hs : 0 ≤ (Pi.single j (1 : ℝ) : E → ℝ) k := by
      simp only [Pi.single_apply]
      split_ifs <;> norm_num
    linarith [hepos n]
  have hxbound : ∀ n k, x n k ≤ 2 := by
    intro n k
    dsimp [x]
    have hs : (Pi.single j (1 : ℝ) : E → ℝ) k ≤ 1 := by
      simp only [Pi.single_apply]
      split_ifs <;> norm_num
    linarith [hele n]
  have hmem : ∀ n, A.mulVec (x n) ∈ B.mulVec '' cube := by
    intro n
    obtain ⟨y, hy, he⟩ := hAB ⟨x n, hxpos n, rfl⟩
    refine ⟨zeroInvisible B y, ?_, ?_⟩
    · constructor
      · intro k
        exact (zero_invisible_bounds hB (fun k => (hy k).le) k).1
      · intro k
        have hb := (zero_invisible_bounds hB (fun k => (hy k).le) k).2
        rw [he] at hb
        exact hb.trans (bounded_observation hA (hxbound n))
    · rw [zero_invisible_preserves hB, he]
  have heps : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hxlim : Tendsto x atTop (𝓝 (Pi.single j (1 : ℝ) : E → ℝ)) := by
    apply tendsto_pi_nhds.2
    intro k
    have ht : Tendsto (fun n => (Pi.single j (1 : ℝ) : E → ℝ) k + ε n) atTop
        (𝓝 ((Pi.single j (1 : ℝ) : E → ℝ) k + 0)) := tendsto_const_nhds.add heps
    simpa only [add_zero] using ht
  have hlim := (continuous_mulVec A).continuousAt.tendsto.comp hxlim
  have hcol : A.mulVec (Pi.single j 1) ∈ B.mulVec '' cube :=
    hclosed.mem_of_tendsto hlim (Eventually.of_forall hmem)
  obtain ⟨y, hy, he⟩ := hcol
  refine ⟨y, hy.1, ?_⟩
  rw [Matrix.mulVec_single] at he
  simpa only [MulOpposite.op_one, one_smul] using! he

/-- Exact equality of strictly positive length images is equivalent to a finite cone certificate. -/
theorem positive_images_iff_certificate {A : Matrix R E ℝ} {B : Matrix R F ℝ}
    (hA : Binary A) (hB : Binary B) :
    PositiveImage A = PositiveImage B ↔ ConeCertificate A B := by
  constructor
  · intro he
    obtain ⟨C, hC, hc⟩ := columns_factorization
      (positive_inclusion_columns (binary_nonnegative hA) hB he.subset)
    obtain ⟨D, hD, hd⟩ := columns_factorization
      (positive_inclusion_columns (binary_nonnegative hB) hA he.symm.subset)
    exact ⟨C, D, hC, hD, hc, hd⟩
  · exact certificate_positive_images

theorem positive_images_iff_cones {A : Matrix R E ℝ} {B : Matrix R F ℝ}
    (hA : Binary A) (hB : Binary B) :
    PositiveImage A = PositiveImage B ↔ ColumnCone A = ColumnCone B := by
  rw [positive_images_iff_certificate hA hB, cones_iff_certificate]

theorem exists_mrca (T : Hierarchy α) {U : Finset α} (hU : U.Nonempty) :
    ∃ C, IsMRCA T U C := by
  classical
  let choices := T.clusters.filter (fun C => U ⊆ C)
  have hne : choices.Nonempty := by
    refine ⟨Finset.univ, ?_⟩
    exact Finset.mem_filter.2 ⟨T.root_mem, Finset.subset_univ U⟩
  obtain ⟨C, hC, hmin⟩ := choices.exists_min_image Finset.card hne
  have hCm : C ∈ T.clusters := (Finset.mem_filter.1 hC).1
  have hUC : U ⊆ C := (Finset.mem_filter.1 hC).2
  refine ⟨C, hCm, hUC, ?_⟩
  intro D hD hUD
  rcases T.laminar C hCm D hD with hCD | hDC | hdis
  · exact hCD
  · have hdcard := hmin D (Finset.mem_filter.2 ⟨hD, hUD⟩)
    have he : D = C := Finset.eq_of_subset_of_card_le hDC hdcard
    simpa only [he] using Finset.Subset.refl C
  · obtain ⟨u, hu⟩ := hU
    exact False.elim (Finset.disjoint_left.1 hdis (hUC hu) (hUD hu))

theorem mrca_spec (T : Hierarchy α) {U : Finset α} (hU : U.Nonempty) :
    IsMRCA T U (mrca T U) := by
  classical
  have hex := exists_mrca T hU
  simp only [mrca, dif_pos hex]
  exact Classical.choose_spec hex

theorem mrca_unique (T : Hierarchy α) {U C D : Finset α}
    (hC : IsMRCA T U C) (hD : IsMRCA T U D) : C = D := by
  exact Finset.Subset.antisymm (hC.2.2 D hD.1 hD.2.1) (hD.2.2 C hC.1 hC.2.1)

/-- Actual ancestral path membership equals the clade-separation incidence predicate. -/
theorem separates_iff_path (T : Hierarchy α) (a b c : α) (e : InternalEdge T) :
    separates e.val a b c ↔ onTriplePath T a b c e := by
  classical
  have hp := mrca_spec T (Finset.insert_nonempty a {b})
  have ht := mrca_spec T (Finset.insert_nonempty a {b, c})
  have ha : a ∈ mrca T {a, b} := hp.2.1 (by simp)
  have hb : b ∈ mrca T {a, b} := hp.2.1 (by simp)
  have hc : c ∈ mrca T {a, b, c} := ht.2.1 (by simp)
  constructor
  · rintro ⟨hae, hbe, hce⟩
    have hpair : ({a, b} : Finset α) ⊆ e.val := by simp [Finset.insert_subset_iff, hae, hbe]
    refine ⟨hp.2.2 e.val e.property.1 hpair, ?_⟩
    have hesub : e.val ⊆ mrca T {a, b, c} := by
      rcases T.laminar e.val e.property.1 _ ht.1 with h | h | h
      · exact h
      · exact False.elim (hce (h hc))
      · exact False.elim (Finset.disjoint_left.1 h hae (ht.2.1 (by simp)))
    apply Finset.ssubset_iff_subset_ne.2
    refine ⟨hesub, ?_⟩
    intro he
    exact hce (he.symm ▸ hc)
  · rintro ⟨hpair, hstrict⟩
    refine ⟨hpair ha, hpair hb, ?_⟩
    intro hce
    have htriple : ({a, b, c} : Finset α) ⊆ e.val := by
      simp [Finset.insert_subset_iff, hpair ha, hpair hb, hce]
    exact (not_le_of_gt hstrict) (ht.2.2 e.val e.property.1 htriple)

theorem tree_path_incidence (T : Hierarchy α) (a b c : R → α)
    (length : InternalEdge T → ℝ) (i : R) :
    triplePathLength T (a i) (b i) (c i) length =
      (tripleIncidence T a b c).mulVec length i := by
  classical
  unfold triplePathLength Matrix.mulVec dotProduct tripleIncidence
  apply Finset.sum_congr rfl
  intro e he
  simp only [← separates_iff_path T]
  split_ifs <;> simp

theorem tree_incidence_binary (T : Hierarchy α) (a b c : R → α) :
    Binary (tripleIncidence T a b c) := by
  classical
  intro i e
  by_cases h : separates e.val (a i) (b i) (c i)
  · exact Or.inr (by simp [tripleIncidence, h])
  · exact Or.inl (by simp [tripleIncidence, h])

theorem separating_clade_is_edge (T : Hierarchy α) {a b c : α} (hab : a ≠ b)
    {C : Finset α} (hC : C ∈ T.clusters) (hs : separates C a b c) :
    ∃ e : InternalEdge T, e.val = C := by
  have hsub : ({a, b} : Finset α) ⊆ C := by simp [Finset.insert_subset_iff, hs.1, hs.2.1]
  have hcard : 2 ≤ C.card := by simpa [hab] using Finset.card_le_card hsub
  have hroot : C ≠ Finset.univ := by intro he; exact hs.2.2 (he.symm ▸ Finset.mem_univ c)
  exact ⟨⟨C, hC, hcard, hroot⟩, rfl⟩

theorem resolved_row_visible (T : Hierarchy α) (a b c : R → α)
    (hab : ∀ i, a i ≠ b i)
    (hdisplay : ∀ i, ∃ C ∈ T.clusters, separates C (a i) (b i) (c i)) :
    ∀ i, ∃ e, tripleIncidence T a b c i e = 1 := by
  classical
  intro i
  obtain ⟨C, hC, hs⟩ := hdisplay i
  obtain ⟨e, he⟩ := separating_clade_is_edge T (hab i) hC hs
  exact ⟨e, by simp [tripleIncidence, he, hs]⟩

/-- The complete anchor-pair cover forces the actual anchor cherry; it is not a normal-form axiom. -/
theorem anchor_pair_clade (T : Hierarchy α) {a b : α}
    (hcover : ∀ c, c ≠ a → c ≠ b →
      ∃ C ∈ T.clusters, separates C a b c) : {a, b} ∈ T.clusters := by
  have hp := mrca_spec T (Finset.insert_nonempty a {b})
  have he : mrca T {a, b} = ({a, b} : Finset α) := by
    apply Finset.Subset.antisymm
    · intro c hc
      by_cases hca : c = a
      · simp [hca]
      by_cases hcb : c = b
      · simp [hcb]
      obtain ⟨C, hC, hs⟩ := hcover c hca hcb
      have hsub : ({a, b} : Finset α) ⊆ C := by simp [Finset.insert_subset_iff, hs.1, hs.2.1]
      exact False.elim (hs.2.2 ((hp.2.2 C hC hsub) hc))
    · exact hp.2.1
  exact he ▸ hp.1

theorem anchor_ancestors_chain (T : Hierarchy α) {a : α} {C D : Finset α}
    (hC : C ∈ T.clusters) (hD : D ∈ T.clusters) (haC : a ∈ C) (haD : a ∈ D) :
    C ⊆ D ∨ D ⊆ C := by
  rcases T.laminar C hC D hD with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact False.elim (Finset.disjoint_left.1 h haC haD)

/-- Failure to coalesce on the internal edge leaves three exchangeable first pairs. -/
theorem msc_history_formula (σ : Fin 3) (t : ℝ) (k : Fin 3) :
    mscProbability σ t k =
      (if k = σ then 1 - Real.exp (-t) else 0) + Real.exp (-t) / 3 := by
  by_cases h : k = σ <;> simp [mscProbability, h] <;> ring

theorem msc_probability_positive {t : ℝ} (ht : 0 ≤ t) (σ k : Fin 3) :
    0 < mscProbability σ t k := by
  have he := Real.exp_pos (-t)
  have hu : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  by_cases h : k = σ
  · simp only [mscProbability, if_pos h]
    linarith
  · simp only [mscProbability, if_neg h]
    positivity

theorem msc_probability_sum (σ : Fin 3) (t : ℝ) :
    ∑ k, mscProbability σ t k = 1 := by
  fin_cases σ <;> norm_num [Fin.sum_univ_succ, mscProbability] <;> ring

theorem msc_probability_le_one {t : ℝ} (ht : 0 ≤ t) (σ k : Fin 3) :
    mscProbability σ t k ≤ 1 := by
  have he := Real.exp_pos (-t)
  have hu : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  by_cases h : k = σ <;> simp only [mscProbability, h, ite_true, ite_false] <;> linarith

theorem likelihood_bounds (σ : R → Fin 3) {t : R → ℝ} (ht : Nonnegative t)
    (n : R → Fin 3 → ℕ) :
    0 ≤ likelihood n (lawVector σ t) ∧ likelihood n (lawVector σ t) ≤ 1 := by
  have h0 : ∀ i k, 0 ≤ (lawVector σ t i k)^(n i k) :=
    fun i k => pow_nonneg (msc_probability_positive (ht i) (σ i) k).le _
  have h1 : ∀ i k, (lawVector σ t i k)^(n i k) ≤ 1 :=
    fun i k => pow_le_one₀ (msc_probability_positive (ht i) (σ i) k).le
      (msc_probability_le_one (ht i) (σ i) k)
  constructor
  · exact Finset.prod_nonneg (fun i hi => Finset.prod_nonneg (fun k hk => h0 i k))
  · exact Finset.prod_le_one₀
      (fun i hi => Finset.prod_nonneg (fun k hk => h0 i k))
      (fun i hi => Finset.prod_le_one₀ (fun k hk => h0 i k) (fun k hk => h1 i k))

theorem visible_positive_length {A : Matrix R E ℝ} (hA : NonnegativeMatrix A)
    (hrow : ∀ i, ∃ j, A i j = 1) {x : E → ℝ} (hx : Positive x) :
    Positive (A.mulVec x) := by
  intro i
  obtain ⟨j, hj⟩ := hrow i
  have hs := Finset.single_le_sum
    (fun k hk => mul_nonneg (hA i k) (hx k).le) (Finset.mem_univ j)
  have hle : x j ≤ A.mulVec x i := by simpa only [Matrix.mulVec, dotProduct, hj, one_mul] using hs
  exact (hx j).trans_le hle

theorem positive_image_lengths {A : Matrix R E ℝ} (hA : NonnegativeMatrix A)
    (hrow : ∀ i, ∃ j, A i j = 1) {t : R → ℝ} (ht : t ∈ PositiveImage A) : Positive t := by
  obtain ⟨x, hx, rfl⟩ := ht
  exact visible_positive_length hA hrow hx

theorem msc_concordant_gt {t : ℝ} (ht : 0 < t) (σ : Fin 3) :
    1 / 3 < mscProbability σ t σ := by
  have he : Real.exp (-t) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  simp only [mscProbability, if_true]
  linarith

theorem msc_discordant_lt {t : ℝ} (ht : 0 < t) {σ k : Fin 3} (hk : k ≠ σ) :
    mscProbability σ t k < 1 / 3 := by
  have he : Real.exp (-t) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  simp only [mscProbability, if_neg hk]
  linarith

theorem msc_length_injective (σ : Fin 3) {t s : ℝ}
    (he : mscProbability σ t = mscProbability σ s) : t = s := by
  have h := congrFun he σ
  simp only [mscProbability, if_true] at h
  have hexp : Real.exp (-t) = Real.exp (-s) := by linarith
  have := Real.exp_injective hexp
  linarith

theorem msc_law_injective {σ τ : Fin 3} {t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    (he : mscProbability σ t = mscProbability τ s) : σ = τ ∧ t = s := by
  have hστ : σ = τ := by
    by_contra hne
    have hleft := msc_concordant_gt ht σ
    have hright := msc_discordant_lt hs hne
    have hh := congrFun he σ
    linarith
  subst τ
  exact ⟨rfl, msc_length_injective σ he⟩

theorem law_vector_injective (σ : R → Fin 3) : Function.Injective (lawVector σ) := by
  intro t s he
  funext i
  exact msc_length_injective (σ i) (congrFun he i)

theorem fixed_labels_family_iff (σ : R → Fin 3) (A : Matrix R E ℝ) (B : Matrix R F ℝ) :
    ProbabilityFamily σ A = ProbabilityFamily σ B ↔ PositiveImage A = PositiveImage B := by
  constructor
  · intro h
    ext t
    constructor
    · intro ht
      have hm : lawVector σ t ∈ ProbabilityFamily σ B := h ▸ ⟨t, ht, rfl⟩
      obtain ⟨s, hs, he⟩ := hm
      exact (law_vector_injective σ he) ▸ hs
    · intro ht
      have hm : lawVector σ t ∈ ProbabilityFamily σ A := h.symm ▸ ⟨t, ht, rfl⟩
      obtain ⟨s, hs, he⟩ := hm
      exact (law_vector_injective σ he) ▸ hs
  · intro h
    unfold ProbabilityFamily
    rw [h]

theorem equal_families_labels {σ τ : R → Fin 3} {A : Matrix R E ℝ} {B : Matrix R F ℝ}
    (hA : NonnegativeMatrix A) (hB : NonnegativeMatrix B)
    (hrowA : ∀ i, ∃ j, A i j = 1) (hrowB : ∀ i, ∃ j, B i j = 1)
    (he : ProbabilityFamily σ A = ProbabilityFamily τ B) : σ = τ := by
  let x : E → ℝ := fun _ => 1
  have hx : Positive x := fun _ => by norm_num
  have hpA : Positive (A.mulVec x) := visible_positive_length hA hrowA hx
  have hm : lawVector σ (A.mulVec x) ∈ ProbabilityFamily τ B := by
    rw [← he]
    exact ⟨A.mulVec x, ⟨x, hx, rfl⟩, rfl⟩
  obtain ⟨t, ht, hlaw⟩ := hm
  have hpB := positive_image_lengths hB hrowB ht
  funext i
  exact (msc_law_injective (hpA i) (hpB i) (congrFun hlaw.symm i)).1

/-- Full criterion: observed rooted labels and the linked path-length cone must both agree. -/
theorem probability_families_iff {σ τ : R → Fin 3} {A : Matrix R E ℝ} {B : Matrix R F ℝ}
    (hA : Binary A) (hB : Binary B)
    (hrowA : ∀ i, ∃ j, A i j = 1) (hrowB : ∀ i, ∃ j, B i j = 1) :
    ProbabilityFamily σ A = ProbabilityFamily τ B ↔
      σ = τ ∧ ColumnCone A = ColumnCone B := by
  constructor
  · intro he
    have hστ := equal_families_labels (binary_nonnegative hA) (binary_nonnegative hB)
      hrowA hrowB he
    subst τ
    refine ⟨rfl, ?_⟩
    exact (positive_images_iff_cones hA hB).1 ((fixed_labels_family_iff σ A B).1 he)
  · rintro ⟨rfl, hc⟩
    exact (fixed_labels_family_iff σ A B).2 ((positive_images_iff_cones hA hB).2 hc)

theorem probability_families_iff_certificate
    {σ τ : R → Fin 3} {A : Matrix R E ℝ} {B : Matrix R F ℝ}
    (hA : Binary A) (hB : Binary B)
    (hrowA : ∀ i, ∃ j, A i j = 1) (hrowB : ∀ i, ∃ j, B i j = 1) :
    ProbabilityFamily σ A = ProbabilityFamily τ B ↔ σ = τ ∧ ConeCertificate A B := by
  rw [probability_families_iff hA hB hrowA hrowB, cones_iff_certificate]

theorem likelihood_values_equal {σ τ : R → Fin 3} {A : Matrix R E ℝ} {B : Matrix R F ℝ}
    (h : ProbabilityFamily σ A = ProbabilityFamily τ B) (n : R → Fin 3 → ℕ) :
    likelihood n '' ProbabilityFamily σ A = likelihood n '' ProbabilityFamily τ B := by
  rw [h]

theorem profiles_equal {σ τ : R → Fin 3} {A : Matrix R E ℝ} {B : Matrix R F ℝ}
    (h : ProbabilityFamily σ A = ProbabilityFamily τ B) (n : R → Fin 3 → ℕ) :
    profile n σ A = profile n τ B := by
  unfold profile
  rw [h]

theorem likelihood_attainment_equal {σ τ : R → Fin 3} {A : Matrix R E ℝ} {B : Matrix R F ℝ}
    (h : ProbabilityFamily σ A = ProbabilityFamily τ B) (n : R → Fin 3 → ℕ) :
    (∃ p ∈ ProbabilityFamily σ A, likelihood n p = profile n σ A) ↔
      ∃ p ∈ ProbabilityFamily τ B, likelihood n p = profile n τ B := by
  rw [h, profiles_equal h n]

/-- Transfer to a richer observation law with the stated common metric encoding and triple marginal.
The hypothesis is sampling consistency of the richer model, not terrace equality. -/
theorem richer_law_families_iff {Ω : Type*} (σ : R → Fin 3)
    (A : Matrix R E ℝ) (B : Matrix R F ℝ)
    (encode : (R → ℝ) → Ω) (marginal : Ω → R → Fin 3 → ℝ)
    (hm : ∀ t ∈ PositiveImage A ∪ PositiveImage B, marginal (encode t) = lawVector σ t) :
    encode '' PositiveImage A = encode '' PositiveImage B ↔ PositiveImage A = PositiveImage B := by
  have hinj : ∀ t ∈ PositiveImage A ∪ PositiveImage B,
      ∀ s ∈ PositiveImage A ∪ PositiveImage B, encode t = encode s → t = s := by
    intro t ht s hs he
    apply law_vector_injective σ
    rw [← hm t ht, ← hm s hs, he]
  constructor
  · intro h
    ext t
    constructor
    · intro ht
      have hmemb : encode t ∈ encode '' PositiveImage B := h ▸ ⟨t, ht, rfl⟩
      obtain ⟨s, hs, he⟩ := hmemb
      have hst := hinj s (Or.inr hs) t (Or.inl ht) he
      exact hst ▸ hs
    · intro ht
      have hmema : encode t ∈ encode '' PositiveImage A := h.symm ▸ ⟨t, ht, rfl⟩
      obtain ⟨s, hs, he⟩ := hmema
      have hst := hinj s (Or.inl hs) t (Or.inr ht) he
      exact hst ▸ hs
  · intro h
    rw [h]

theorem mem_row_support (A : Matrix R E ℝ) (i : R) (e : E) :
    e ∈ rowSupport A i ↔ A i e = 1 := by
  classical
  simp [rowSupport]

theorem mem_column_support (A : Matrix R E ℝ) (e : E) (i : R) :
    i ∈ columnSupport A e ↔ A i e = 1 := by
  classical
  simp [columnSupport]

theorem mem_principal_upper (A : Matrix R E ℝ) (i j : R) :
    j ∈ principalUpper A i ↔ rowSupport A i ⊆ rowSupport A j := by
  classical
  simp [principalUpper]

theorem nested_columns_rows_total {A : Matrix R E ℝ} (hA : NestedColumns A) (i j : R) :
    rowSupport A i ⊆ rowSupport A j ∨ rowSupport A j ⊆ rowSupport A i := by
  classical
  by_cases hij : rowSupport A i ⊆ rowSupport A j
  · exact Or.inl hij
  · right
    by_contra hji
    obtain ⟨e, hei, hej⟩ := Finset.not_subset.1 hij
    obtain ⟨f, hfj, hfi⟩ := Finset.not_subset.1 hji
    have hie : i ∈ columnSupport A e := by simpa only [mem_column_support, mem_row_support] using hei
    have hjf : j ∈ columnSupport A f := by simpa only [mem_column_support, mem_row_support] using hfj
    rcases hA e f with h | h
    · exact hfi (by simpa only [mem_column_support, mem_row_support] using h hie)
    · exact hej (by simpa only [mem_column_support, mem_row_support] using h hjf)

/-- Every visible column of a nested family is a principal upper set of the row preorder. -/
theorem column_is_principal {A : Matrix R E ℝ} (hA : NestedColumns A) (e : E)
    (hne : (columnSupport A e).Nonempty) :
    ∃ i, columnSupport A e = principalUpper A i := by
  classical
  obtain ⟨i, hi, hmin⟩ := (columnSupport A e).exists_min_image
    (fun i => (rowSupport A i).card) hne
  refine ⟨i, ?_⟩
  ext j
  rw [mem_principal_upper]
  constructor
  · intro hj
    rcases nested_columns_rows_total hA i j with h | h
    · exact h
    · have he : rowSupport A j = rowSupport A i :=
        Finset.eq_of_subset_of_card_le h (hmin j hj)
      rw [he]
  · intro h
    have hei : e ∈ rowSupport A i := by
      simpa only [mem_column_support, mem_row_support] using hi
    simpa only [mem_column_support, mem_row_support] using h hei

/-- Conversely, every row's principal upper set occurs as a column when all rows are visible. -/
theorem principal_is_column {A : Matrix R E ℝ} (hA : NestedColumns A)
    (hrow : ∀ i, ∃ e, A i e = 1) (i : R) :
    ∃ e, columnSupport A e = principalUpper A i := by
  classical
  have hne : (rowSupport A i).Nonempty := by
    obtain ⟨e, he⟩ := hrow i
    exact ⟨e, (mem_row_support A i e).2 he⟩
  obtain ⟨e, hei, hmin⟩ := (rowSupport A i).exists_min_image
    (fun e => (columnSupport A e).card) hne
  refine ⟨e, ?_⟩
  ext j
  rw [mem_principal_upper]
  constructor
  · intro hje
    intro f hfi
    by_contra hfj
    have hjf : j ∉ columnSupport A f := by
      simpa only [mem_column_support, mem_row_support] using hfj
    rcases hA e f with h | h
    · exact hjf (h hje)
    · have heq : columnSupport A f = columnSupport A e :=
        Finset.eq_of_subset_of_card_le h (hmin f hfi)
      exact hjf (heq.symm ▸ hje)
  · intro h
    simpa only [mem_column_support, mem_row_support] using h hei

theorem binary_column_eq_of_support {A : Matrix R E ℝ} {B : Matrix R F ℝ}
    (hA : Binary A) (hB : Binary B) {e : E} {f : F}
    (he : columnSupport A e = columnSupport B f) : (fun i => A i e) = fun i => B i f := by
  funext i
  have hm : A i e = 1 ↔ B i f = 1 := by
    rw [← mem_column_support, ← mem_column_support, he]
  rcases hA i e with h | h
  · rw [h]
    rcases hB i f with hb | hb
    · exact hb.symm
    · have := hm.2 hb
      rw [h] at this
      norm_num at this
  · rw [h, hm.1 h]

theorem equal_row_order_cones {A : Matrix R E ℝ} {B : Matrix R F ℝ}
    (hA : Binary A) (hB : Binary B) (hcA : NestedColumns A) (hcB : NestedColumns B)
    (hrA : ∀ i, ∃ e, A i e = 1) (hrB : ∀ i, ∃ e, B i e = 1)
    (hord : ∀ i j, rowSupport A i ⊆ rowSupport A j ↔ rowSupport B i ⊆ rowSupport B j) :
    ColumnCone A = ColumnCone B := by
  classical
  have hprincipal : ∀ i, principalUpper A i = principalUpper B i := by
    intro i
    ext j
    simpa only [mem_principal_upper] using hord i j
  have hcolsAB : ∀ e, (fun i => A i e) ∈ ColumnCone B := by
    intro e
    by_cases hne : (columnSupport A e).Nonempty
    · obtain ⟨i, hi⟩ := column_is_principal hcA e hne
      obtain ⟨f, hf⟩ := principal_is_column hcB hrB i
      have heq : columnSupport A e = columnSupport B f := by rw [hi, hf, hprincipal]
      rw [binary_column_eq_of_support hA hB heq]
      exact column_in_cone B f
    · have hz : (fun i => A i e) = 0 := by
        funext i
        rcases hA i e with h | h
        · exact h
        · exact False.elim (hne ⟨i, (mem_column_support A e i).2 h⟩)
      rw [hz]
      exact ⟨0, (fun _ => le_rfl), by simp⟩
  have hcolsBA : ∀ f, (fun i => B i f) ∈ ColumnCone A := by
    intro f
    by_cases hne : (columnSupport B f).Nonempty
    · obtain ⟨i, hi⟩ := column_is_principal hcB f hne
      obtain ⟨e, he⟩ := principal_is_column hcA hrA i
      have heq : columnSupport A e = columnSupport B f := by rw [he, hi, hprincipal]
      rw [← binary_column_eq_of_support hA hB heq]
      exact column_in_cone A e
    · have hz : (fun i => B i f) = 0 := by
        funext i
        rcases hB i f with h | h
        · exact h
        · exact False.elim (hne ⟨i, (mem_column_support B f i).2 h⟩)
      rw [hz]
      exact ⟨0, (fun _ => le_rfl), by simp⟩
  obtain ⟨C, hC, heC⟩ := columns_factorization hcolsAB
  obtain ⟨D, hD, heD⟩ := columns_factorization hcolsBA
  exact certificate_cones ⟨C, D, hC, hD, heC, heD⟩

theorem row_subset_coordinates {A : Matrix R E ℝ} (hA : Binary A)
    {i j : R} (hij : rowSupport A i ⊆ rowSupport A j)
    {x : E → ℝ} (hx : Nonnegative x) : A.mulVec x i ≤ A.mulVec x j := by
  classical
  unfold Matrix.mulVec dotProduct
  apply Finset.sum_le_sum
  intro e he
  change A i e * x e ≤ A j e * x e
  rcases hA i e with hi | hi
  · rw [hi, zero_mul]
    exact mul_nonneg (binary_nonnegative hA j e) (hx e)
  · have hj : A j e = 1 := (mem_row_support A j e).1 (hij ((mem_row_support A i e).2 hi))
    rw [hi, hj]

theorem row_strict_coordinates {A : Matrix R E ℝ} (hA : Binary A)
    {i j : R} (hij : rowSupport A i ⊂ rowSupport A j)
    {x : E → ℝ} (hx : Positive x) : A.mulVec x i < A.mulVec x j := by
  classical
  have hsub : rowSupport A i ⊆ rowSupport A j := hij.le
  obtain ⟨e, hej, hei⟩ := Finset.not_subset.1 (not_le_of_gt hij)
  have hstrict : A i e * x e < A j e * x e := by
    have hj : A j e = 1 := (mem_row_support A j e).1 hej
    have hi : A i e = 0 := (hA i e).resolve_right (fun hi => hei ((mem_row_support A i e).2 hi))
    simpa only [hi, hj, zero_mul, one_mul] using hx e
  unfold Matrix.mulVec dotProduct
  apply Finset.sum_lt_sum
  · intro f hf
    change A i f * x f ≤ A j f * x f
    rcases hA i f with hi | hi
    · rw [hi, zero_mul]
      exact mul_nonneg (binary_nonnegative hA j f) (hx f).le
    · have hj : A j f = 1 := (mem_row_support A j f).1 (hsub ((mem_row_support A i f).2 hi))
      rw [hi, hj]
  · exact ⟨e, Finset.mem_univ e, hstrict⟩

/-- One positive observation vector exactly records the ordered blocks of a nested-column model. -/
theorem nested_coordinate_order {A : Matrix R E ℝ} (hA : Binary A) (hc : NestedColumns A)
    {x : E → ℝ} (hx : Positive x) (i j : R) :
    A.mulVec x i ≤ A.mulVec x j ↔ rowSupport A i ⊆ rowSupport A j := by
  constructor
  · intro h
    rcases nested_columns_rows_total hc i j with hsub | hsub
    · exact hsub
    · by_contra hn
      have hs : rowSupport A j ⊂ rowSupport A i := lt_of_le_not_ge hsub hn
      exact (not_le_of_gt (row_strict_coordinates hA hs hx)) h
  · intro h
    exact row_subset_coordinates hA h (fun e => (hx e).le)

theorem nested_images_iff_order {A : Matrix R E ℝ} {B : Matrix R F ℝ}
    (hA : Binary A) (hB : Binary B) (hcA : NestedColumns A) (hcB : NestedColumns B)
    (hrA : ∀ i, ∃ e, A i e = 1) (hrB : ∀ i, ∃ e, B i e = 1) :
    PositiveImage A = PositiveImage B ↔
      ∀ i j, rowSupport A i ⊆ rowSupport A j ↔ rowSupport B i ⊆ rowSupport B j := by
  constructor
  · intro h
    let x : E → ℝ := fun _ => 1
    have hx : Positive x := fun _ => by norm_num
    have hm : A.mulVec x ∈ PositiveImage B := h ▸ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, he⟩ := hm
    intro i j
    rw [← nested_coordinate_order hA hcA hx, ← nested_coordinate_order hB hcB hy, he]
  · intro h
    exact (positive_images_iff_cones hA hB).2 (equal_row_order_cones hA hB hcA hcB hrA hrB h)

theorem nested_common_point_equal {A : Matrix R E ℝ} {B : Matrix R F ℝ}
    (hA : Binary A) (hB : Binary B) (hcA : NestedColumns A) (hcB : NestedColumns B)
    (hrA : ∀ i, ∃ e, A i e = 1) (hrB : ∀ i, ∃ e, B i e = 1)
    {t : R → ℝ} (htA : t ∈ PositiveImage A) (htB : t ∈ PositiveImage B) :
    PositiveImage A = PositiveImage B := by
  obtain ⟨x, hx, heA⟩ := htA
  obtain ⟨y, hy, heB⟩ := htB
  apply (nested_images_iff_order hA hB hcA hcB hrA hrB).2
  intro i j
  rw [← nested_coordinate_order hA hcA hx, ← nested_coordinate_order hB hcB hy, heA, heB]

theorem nested_images_equal_or_disjoint {A : Matrix R E ℝ} {B : Matrix R F ℝ}
    (hA : Binary A) (hB : Binary B) (hcA : NestedColumns A) (hcB : NestedColumns B)
    (hrA : ∀ i, ∃ e, A i e = 1) (hrB : ∀ i, ∃ e, B i e = 1) :
    PositiveImage A = PositiveImage B ∨ Disjoint (PositiveImage A) (PositiveImage B) := by
  by_cases h : ∃ t, t ∈ PositiveImage A ∧ t ∈ PositiveImage B
  · obtain ⟨t, htA, htB⟩ := h
    exact Or.inl (nested_common_point_equal hA hB hcA hcB hrA hrB htA htB)
  · right
    rw [Set.disjoint_left]
    intro t htA htB
    exact h ⟨t, htA, htB⟩

/-- In an actual tree, anchor-containing clades form a chain; off-path columns are zero. -/
theorem anchor_incidence_nested {α : Type*} [Fintype α] [DecidableEq α]
    (T : Hierarchy α) (a b : α) (c : R → α) :
    NestedColumns (tripleIncidence T (fun _ => a) (fun _ => b) c) := by
  classical
  let A := tripleIncidence T (fun _ => a) (fun _ => b) c
  have hm : ∀ (e : InternalEdge T) (i : R),
      i ∈ columnSupport A e ↔ separates e.val a b (c i) := by
    intro e i
    by_cases hs : separates e.val a b (c i)
    · simp [A, mem_column_support, tripleIncidence, hs]
    · simp [A, mem_column_support, tripleIncidence, hs]
  intro e f
  by_cases he : a ∈ e.val ∧ b ∈ e.val
  · by_cases hf : a ∈ f.val ∧ b ∈ f.val
    · rcases anchor_ancestors_chain T e.property.1 f.property.1 he.1 hf.1 with h | h
      · right
        intro i hi
        have hs := (hm f i).1 hi
        exact (hm e i).2 ⟨he.1, he.2, fun hc => hs.2.2 (h hc)⟩
      · left
        intro i hi
        have hs := (hm e i).1 hi
        exact (hm f i).2 ⟨hf.1, hf.2, fun hc => hs.2.2 (h hc)⟩
    · right
      intro i hi
      have hs := (hm f i).1 hi
      exact False.elim (hf ⟨hs.1, hs.2.1⟩)
  · left
    intro i hi
    have hs := (hm e i).1 hi
    exact False.elim (he ⟨hs.1, hs.2.1⟩)

/-- Complete anchor-cover terrace classes are exactly their ordered outgroup blocks. -/
theorem anchor_families_iff_order {α : Type*} [Fintype α] [DecidableEq α]
    (T U : Hierarchy α) (a b : α) (c : R → α) (hab : a ≠ b)
    (hT : ∀ i, ∃ C ∈ T.clusters, separates C a b (c i))
    (hU : ∀ i, ∃ C ∈ U.clusters, separates C a b (c i)) :
    ProbabilityFamily (fun _ => 0) (tripleIncidence T (fun _ => a) (fun _ => b) c) =
      ProbabilityFamily (fun _ => 0) (tripleIncidence U (fun _ => a) (fun _ => b) c) ↔
    ∀ i j,
      rowSupport (tripleIncidence T (fun _ => a) (fun _ => b) c) i ⊆
          rowSupport (tripleIncidence T (fun _ => a) (fun _ => b) c) j ↔
      rowSupport (tripleIncidence U (fun _ => a) (fun _ => b) c) i ⊆
          rowSupport (tripleIncidence U (fun _ => a) (fun _ => b) c) j := by
  rw [fixed_labels_family_iff]
  exact nested_images_iff_order (tree_incidence_binary T _ _ _) (tree_incidence_binary U _ _ _)
    (anchor_incidence_nested T a b c) (anchor_incidence_nested U a b c)
    (resolved_row_visible T _ _ _ (fun _ => hab) hT)
    (resolved_row_visible U _ _ _ (fun _ => hab) hU)

theorem two_row_likelihood (t : Fin 2 → ℝ) :
    likelihood separationCounts (lawVector (fun _ => 0) t) =
      (Real.exp (-(t 0)) / 3)^2 * (1 - 2 * Real.exp (-(t 1)) / 3)^2 := by
  norm_num [likelihood, separationCounts, lawVector, mscProbability, Fin.prod_univ_succ] <;> ring_nf <;> simp

theorem balanced_fixture_coordinates (x : Fin 2 → ℝ) :
    balancedFixture.mulVec x = fun _ => x 0 := by
  funext i
  norm_num [balancedFixture, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem ordered_fixture_coordinates (x : Fin 2 → ℝ) :
    orderedFixture.mulVec x 0 = x 0 ∧ orderedFixture.mulVec x 1 = x 0 + x 1 := by
  norm_num [orderedFixture, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem balanced_fixture_bound {x : Fin 2 → ℝ} (hx : Positive x) :
    likelihood separationCounts
      (lawVector (fun _ => 0) (balancedFixture.mulVec x)) ≤ 1 / 64 := by
  rw [two_row_likelihood, balanced_fixture_coordinates]
  let p := 1 - 2 * Real.exp (-(x 0)) / 3
  let q := Real.exp (-(x 0)) / 3
  have hp : 0 ≤ p := (msc_probability_positive (hx 0).le (0 : Fin 3) 0).le
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hsum : p + 2 * q = 1 := by dsimp [p, q]; ring
  have hsq : (p + 2 * q)^2 = 1 := by rw [hsum]; norm_num
  have hpq : 0 ≤ p * q := mul_nonneg hp hq
  have hu : p * q ≤ 1 / 8 := by nlinarith [sq_nonneg (p - 2 * q), hsq]
  have hb := mul_nonneg (sub_nonneg.2 hu) (add_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8) hpq)
  change q^2 * p^2 ≤ 1 / 64
  nlinarith

theorem ordered_lengths_positive : Positive orderedLengths := by
  intro i
  exact Real.log_pos (by norm_num : (1 : ℝ) < 2)

theorem ordered_fixture_likelihood :
    likelihood separationCounts
      (lawVector (fun _ => 0) (orderedFixture.mulVec orderedLengths)) = 25 / 1296 := by
  rw [two_row_likelihood, (ordered_fixture_coordinates orderedLengths).1,
    (ordered_fixture_coordinates orderedLengths).2]
  norm_num [orderedLengths, neg_add, Real.exp_add, Real.exp_neg,
    Real.exp_log (by norm_num : (0 : ℝ) < 2)]

/-- A supplied positive caterpillar setting uniformly beats every positive balanced setting. -/
theorem four_taxon_score_separation {x : Fin 2 → ℝ} (hx : Positive x) :
    likelihood separationCounts (lawVector (fun _ => 0) (balancedFixture.mulVec x)) <
      likelihood separationCounts (lawVector (fun _ => 0) (orderedFixture.mulVec orderedLengths)) := by
  rw [ordered_fixture_likelihood]
  exact (balanced_fixture_bound hx).trans_lt (by norm_num)

theorem four_taxon_profile_separation :
    profile separationCounts (fun _ => 0) balancedFixture <
      profile separationCounts (fun _ => 0) orderedFixture := by
  have hne : (likelihood separationCounts '' ProbabilityFamily (fun _ => 0) balancedFixture).Nonempty := by
    let x : Fin 2 → ℝ := fun _ => 1
    have hx : Positive x := fun _ => by norm_num
    exact ⟨_, ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩⟩
  have ha : profile separationCounts (fun _ => 0) balancedFixture ≤ 1 / 64 := by
    apply csSup_le hne
    rintro v ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
    exact balanced_fixture_bound hx
  have hn : NonnegativeMatrix orderedFixture := by
    intro i e
    dsimp [orderedFixture]
    split_ifs <;> norm_num
  have hbounded : BddAbove (likelihood separationCounts ''
      ProbabilityFamily (fun _ => 0) orderedFixture) := by
    refine ⟨1, ?_⟩
    rintro v ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
    exact (likelihood_bounds (fun _ => 0)
      (mulVec_nonnegative hn (fun e => (hx e).le)) separationCounts).2
  have hb : (25 : ℝ) / 1296 ≤ profile separationCounts (fun _ => 0) orderedFixture := by
    rw [← ordered_fixture_likelihood]
    apply le_csSup hbounded
    exact ⟨_, ⟨_, ⟨orderedLengths, ordered_lengths_positive, rfl⟩, rfl⟩, rfl⟩
  exact (ha.trans_lt (by norm_num : (1 : ℝ) / 64 < 25 / 1296)).trans_le hb

end LinkedTerracesChallenge
