module
public import SkeletonLaw.Model
public import SkeletonLaw.Exponential
import Mathlib.Tactic
@[expose] public noncomputable section
namespace SkeletonLaw
open Finset Real Filter Topology
open scoped Classical

theorem constant (P : Profile) (x : ℝ) : mass P.rows P.p (fun _ => x) = x := by
  unfold mass
  rw [← sum_mul,P.norm,one_mul]

theorem factorBounds (P : Profile) (v : ℝ) (hv : 0 ≤ v) (hi : v ≤ 1)
    (i : ℕ) (r : i ∈ P.rows) (j : ℕ) (s : j ∈ P.blocks i) :
    0 ≤ factor P v i j ∧ factor P v i j ≤ 1 ∧ 1 - factor P v i j ≤ risk P i j := by
  let f := eventWeight v (P.active i j) (P.rate i j)
  have u (o : ℕ) (ho : o ∈ P.outcomes i j) : 0 ≤ f o ∧ f o ≤ 1 := by
    have a := P.unit i r j s o ho
    exact ⟨mul_nonneg (pow_nonneg hv _) a.1,
      (mul_le_of_le_one_left a.1 (pow_le_one₀ hv hi)).trans a.2⟩
  unfold factor risk mass
  have h := P.nonneg i r j s
  refine ⟨sum_nonneg fun o ho => mul_nonneg (h o ho) (u o ho).1,?_,?_⟩
  · refine le_trans ?_ (P.total i r j s).le
    exact sum_le_sum fun o ho => mul_le_of_le_one_right (h o ho) (u o ho).2
  · conv_lhs => lhs; rw [← P.total i r j s]
    rw [← sum_sub_distrib]
    apply sum_le_sum
    intro o ho
    dsimp only
    split
    · rename_i a
      simp [eventWeight,a,P.empty i r j s o ho a]
    rw [mul_one]
    exact sub_le_self _ (mul_nonneg (h o ho) (u o ho).1)

theorem omitRisk (s t : Finset ℕ) (sub : t ⊆ s) (u d : ℕ → ℝ)
    (unit : ∀ i ∈ s, 0 ≤ u i ∧ u i ≤ 1 ∧ 1 - u i ≤ d i) :
    |(∏ i ∈ s, u i) - ∏ i ∈ t, u i| ≤ ∑ i ∈ s \ t, d i := by
  have p (r : Finset ℕ) (h : r ⊆ s) : 0 ≤ ∏ i ∈ r, u i ∧ (∏ i ∈ r, u i) ≤ 1 :=
    ⟨prod_nonneg (fun i hi => (unit i (h hi)).1), prod_le_one₀
      (fun i hi => (unit i (h hi)).1) (fun i hi => (unit i (h hi)).2.1)⟩
  have l (r : Finset ℕ) (h : r ⊆ s) : 1 - (∏ i ∈ r, u i) ≤ ∑ i ∈ r, d i := by
    induction r using Finset.induction_on with
    | empty => simp
    | @insert i r hi ih =>
      have k : r ⊆ s := fun _ hy => h (mem_insert_of_mem hy)
      have g := unit i (h (mem_insert_self _ _))
      rw [prod_insert hi,sum_insert hi]
      nlinarith [ih k,g.2.2,mul_nonneg (sub_nonneg.mpr g.2.1) (sub_nonneg.mpr (p r k).2)]
  have m : s \ t ⊆ s := sdiff_subset
  rw [← prod_sdiff sub,← sub_one_mul,abs_mul,abs_of_nonneg (p t sub).1,
    abs_of_nonpos (sub_nonpos.mpr (p _ m).2),neg_sub]
  exact (mul_le_of_le_one_right (sub_nonneg.mpr (p _ m).2) (p t sub).2).trans (l _ m)

theorem transfer (P : Profile) (W : Window) (v L ε : ℝ)
    (hv : 0 ≤ v) (hi : v ≤ 1) (hl : 0 ≤ L) (he : 0 ≤ ε) (h : Estimates P W v L ε) :
    |partition P v - exp (-L)| ≤ 4*ε := by
  let y (i : ℕ) := ∏ j ∈ W.useBlocks i, factor P v i j
  have drop : |partition P v - mass P.rows P.p y| ≤ ε := by
    exact (deviation _ _ _ _ _ P.pos (fun i r =>
      omitRisk _ _ (h.sub i r) _ _ (factorBounds P v hv hi i r))).trans h.outside
  have z (i : ℕ) (r : i ∈ P.rows) :
      |y i - exp (-L)| ≤ 2*ε + (1 - hit W.keep i) := by
    have u (j : ℕ) (s : j ∈ W.useBlocks i) : 0 ≤ factor P v i j ∧ factor P v i j ≤ 1 := by
      have g := factorBounds P v hv hi i r j (h.sub i r s)
      exact ⟨g.1,g.2.1⟩
    by_cases t : i ∈ W.keep
    · simp only [hit,ite_eq_left t,sub_self,add_zero]
      have q := (prodBound _ _ _ _ u (h.pos i r t) (h.localError i r t)).trans (h.small i r t)
      have a := (expGap _ L (sum_nonneg (h.pos i r t)) hl).trans (h.intensity i r t)
      rw [two_mul]
      exact (abs_sub_le _ _ _).trans (add_le_add q a)
    have b : 0 ≤ y i := prod_nonneg fun j s => (u j s).1
    have a : y i ≤ 1 := prod_le_one₀ (fun j s => (u j s).1) (fun j s => (u j s).2)
    simp only [hit,ite_eq_right t,sub_zero]
    rw [abs_le]
    constructor <;> linarith [exp_pos (-L),exp_le_one_iff.mpr (neg_nonpos.mpr hl)]
  have g := deviation _ _ y (fun _ => exp (-L)) _ P.pos z
  rw [constant] at g
  unfold mass at g
  simp only [mul_add,sum_add_distrib,← sum_mul,P.norm,one_mul] at g
  have k := abs_sub_le (partition P v) (mass P.rows P.p y) (exp (-L))
  unfold mass at drop k
  linarith [h.bad]

end SkeletonLaw
