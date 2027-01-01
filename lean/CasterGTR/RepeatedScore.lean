module

public import CasterGTR.Accessible
import Mathlib.Analysis.Matrix.Normed

/-! # Equal-rate eigenfunctions and a strict species quartet gap -/

@[expose] public noncomputable section

open Finset MeasureTheory Phylogenetics Caster Wastral NormedSpace
open scoped Matrix.Norms.Operator

namespace CasterGTR.Repeated

variable {α : Type*} [Fintype α] [DecidableEq α] {Q : Matrix α α ℝ}
  {π f g : α → ℝ} {rate : ℝ}

/-- Every state is reachable along edges with positive jump rate. -/
def Connected (Q : Matrix α α ℝ) : Prop :=
  ∀ i j, Relation.ReflTransGen (fun a b => 0 < Q a b) i j

/-- In an irreducible chain, a path of positive rates contributes a positive
term to the series for the exponential of a diagonal shift of the generator. -/
theorem transition_pos (hQ : IsRateMatrix Q) (hc : Connected Q) {x : ℝ} (hx : 0 < x)
    (i j : α) : 0 < transition Q x i j := by
  exact (reach_iff_pos hQ hx i j).mp (hc i j)

/-- The two terms exchange the roles of the two eigenfunctions. -/
def weight (f g : α → ℝ) (a b c d : α) : ℝ :=
  f a * f b * g c * g d + g a * g b * f c * f d

omit [Fintype α] [DecidableEq α] in
theorem symmetric (f g : α → ℝ) : IsQuartetSymmetric (weight f g) := by
  refine ⟨fun a b c d => ?_, fun a b c d => ?_, fun a b c d => ?_⟩ <;>
    unfold weight <;> ring

/-- The loss from crossing the two pairs of leaves, given the internal states. -/
def gap (π : α → ℝ) (Q : Matrix α α ℝ) (rate : ℝ) (f g : α → ℝ) (L x : ℝ) : ℝ :=
  Real.exp (-(rate * L)) *
    ∑ i, ∑ j, π i * transition Q x i j * (f i * g j - f j * g i) ^ 2

theorem gap_zero (π : α → ℝ) (Q : Matrix α α ℝ) (rate : ℝ) (f g : α → ℝ) (L : ℝ) :
    gap π Q rate f g L 0 = 0 := by
  simp [gap, transition, Matrix.one_apply, mul_ite, ite_mul]

omit [Fintype α] [DecidableEq α] in
theorem minor_ne_zero (hind : LinearIndependent ℝ ![f, g]) :
    ∃ i j, f i * g j - f j * g i ≠ 0 := by
  obtain ⟨hg, hfg⟩ := linearIndependent_fin2.mp hind
  change g ≠ 0 at hg
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hg
  change g j ≠ 0 at hj
  by_contra! h
  apply hfg (f j / g j)
  change (f j / g j) • g = f
  funext i
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff hj]
  exact (sub_eq_zero.mp (h i j)).symm

/-- A nonconstant mode decays strictly. At a largest absolute entry,
averaging a positive row against the mode strictly decreases its projection
onto that entry. -/
theorem Mode.rate_pos (hf : Mode Q rate f) (hQ : IsRateMatrix Q) (hc : Connected Q)
    (hn : ∃ u v, f u ≠ f v) : 0 < rate := by
  obtain ⟨u, v, huv⟩ := hn
  obtain ⟨i, _, hi⟩ := exists_max_image univ (fun k => f k ^ 2) ⟨u, mem_univ _⟩
  obtain ⟨j, hj⟩ : ∃ j, f j ≠ f i := by
    by_contra! h
    exact huv ((h u).trans (h v).symm)
  have ht : ∀ k, 0 < transition Q 1 i k := transition_pos hQ hc one_pos i
  have hpos : 0 < ∑ k, transition Q 1 i k * ((f i - f k) * f i) := by
    refine sum_pos' (fun k _ => mul_nonneg (ht k).le ?_) ⟨j, mem_univ _, mul_pos (ht j) ?_⟩
    · nlinarith [hi k (mem_univ _), sq_nonneg (f k - f i)]
    · nlinarith [hi j (mem_univ _), sq_pos_of_ne_zero (sub_ne_zero.mpr hj)]
  simp only [← mul_assoc, mul_sub, sum_sub_distrib, ← sum_mul, cons_transition_row hQ,
    hf.transition_eq, mul_one, one_mul] at hpos
  by_contra! h
  have he : 1 ≤ Real.exp (-rate) := Real.one_le_exp (neg_nonneg.mpr h)
  nlinarith [mul_nonneg (sub_nonneg.mpr he) (sq_nonneg (f i))]

/-- The stationary mode cannot participate in an independent pair. -/
theorem repeated_rate_pos (hQ : IsRateMatrix Q) (hc : Connected Q)
    (hf : Mode Q rate f) (hg : Mode Q rate g) (hind : LinearIndependent ℝ ![f, g]) :
    0 < rate := by
  obtain ⟨i, j, hij⟩ := minor_ne_zero hind
  by_cases h : f i = f j
  · apply hg.rate_pos hQ hc
    exact ⟨i, j, fun he => hij (by rw [h, he, sub_self])⟩
  · exact hf.rate_pos hQ hc ⟨i, j, h⟩

/-- A positive contribution to the expected squared determinant requires
a nonzero minor and a transition of positive probability. Paper `lem:minor`. -/
theorem visible_iff_gap_pos (hπ : ∀ i, 0 < π i) (hQ : IsRateMatrix Q)
    (rate L x : ℝ) (hx : 0 < x) : Visible Q f g ↔ 0 < gap π Q rate f g L x := by
  have ht (u v : α) : 0 ≤ π u * transition Q x u v :=
    mul_nonneg (hπ u).le (Matrix.exp_smul_nonneg hQ.nonneg hx.le u v)
  have hterm (u v : α) : 0 ≤ π u * transition Q x u v * (f u * g v - f v * g u) ^ 2 :=
    mul_nonneg (ht u v) (sq_nonneg _)
  rw [gap, mul_pos_iff_of_pos_left (Real.exp_pos _),
    sum_pos_iff_of_nonneg (fun u _ => sum_nonneg fun v _ => hterm u v)]
  constructor
  · rintro ⟨i, j, hr, hd⟩
    exact ⟨i, mem_univ i, sum_pos' (fun v _ => hterm i v) ⟨j, mem_univ j,
      mul_pos (mul_pos (hπ i) ((reach_iff_pos hQ hx i j).mp hr)) (sq_pos_iff.mpr hd)⟩⟩
  · rintro ⟨i, _, hi⟩
    obtain ⟨j, _, hj⟩ := (sum_pos_iff_of_nonneg (fun v _ => hterm i v)).mp hi
    exact ⟨i, j, (reach_iff_pos hQ hx i j).mpr
      (pos_of_mul_pos_right (pos_of_mul_pos_left hj (sq_nonneg _)) (hπ i).le),
      sq_pos_iff.mp (pos_of_mul_pos_right hj (ht i j))⟩

theorem visible_gap_pos (hπ : ∀ i, 0 < π i) (hQ : IsRateMatrix Q) (hv : Visible Q f g)
    (rate L x : ℝ) (hx : 0 < x) : 0 < gap π Q rate f g L x :=
  (visible_iff_gap_pos hπ hQ rate L x hx).mp hv

omit [Fintype α] [DecidableEq α] in
theorem visible_of_independent (hc : Connected Q) (hind : LinearIndependent ℝ ![f,g]) :
    Visible Q f g := by
  obtain ⟨i,j,hij⟩ := minor_ne_zero hind
  exact ⟨i,j,hc i j,hij⟩

theorem gap_pos (hπ : ∀ i, 0 < π i) (hQ : IsRateMatrix Q) (hc : Connected Q)
    (hind : LinearIndependent ℝ ![f, g]) (rate L x : ℝ) (hx : 0 < x) :
    0 < gap π Q rate f g L x := by
  exact visible_gap_pos hπ hQ (visible_of_independent hc hind) rate L x hx

private theorem mean_add (π : α → ℝ) (Q : Matrix α α ℝ) (a b c d x : ℝ)
    (w w' : α → α → α → α → ℝ) :
    cons_quartetMean (quartetPatternProb π Q) a b c d x
      (fun i j k l => w i j k l + w' i j k l) =
    cons_quartetMean (quartetPatternProb π Q) a b c d x w +
    cons_quartetMean (quartetPatternProb π Q) a b c d x w' := by
  simp only [cons_quartetMean, mul_add, sum_add_distrib]

/-- On any gene quartet, the alternatives have identical means. The
displayed split beats each by the expected squared determinant. Paper `lem:minor`. -/
theorem hasGap (π : α → ℝ) (hf : Mode Q rate f) (hg : Mode Q rate g) :
    cons_HasGap (quartetPatternProb π Q) (weight f g) (gap π Q rate f g) := by
  intro a b c d x
  have h₁ : toACBD (weight f g) = fun i j k l =>
      f i * g j * f k * g l + g i * f j * g k * f l := by
    funext i j k l
    unfold toACBD weight
    ring
  have h₂ : toADBC (weight f g) = fun i j k l =>
      f i * g j * g k * f l + g i * f j * f k * g l := by
    funext i j k l
    unfold toADBC weight
    ring
  rw [h₁, h₂]
  unfold weight gap
  simp only [mean_add, productMean π hf hf hg hg, productMean π hg hg hf hf,
    productMean π hf hg hf hg, productMean π hg hf hg hf, productMean π hf hg hg hf,
    productMean π hg hf hf hg, ← mul_add, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  constructor <;> refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_ <;> ring

omit [DecidableEq α] in
theorem bounded (f g : α → ℝ) : ∃ B : ℝ, ∀ a b c d, |weight f g a b c d| ≤ B := by
  let W : α × α × α × α → ℝ := fun p => |weight f g p.1 p.2.1 p.2.2.1 p.2.2.2|
  exact ⟨∑ p, W p, fun a b c d => single_le_sum
    (f := W) (fun _ _ => abs_nonneg _) (mem_univ (a,b,c,d))⟩

/-- The species quartet has strictly higher expected score under the
multispecies coalescent for every admissible population-specific rate field. -/
theorem mscGap (hπ : ∀ i, 0 < π i) (hπ₁ : ∑ i, π i = 1)
    (hQ : IsRateMatrix Q) (hrev : IsReversible π Q)
    (hf : Mode Q rate f) (hg : Mode Q rate g) (hv : Visible Q f g)
    {S : QuartetSpeciesTree} (hS : S.IsValid) (hx : 0 < S.f) {ρ : RateField}
    (hρ : IsQuartetRate ρ) :
    let mean := fun w => ∫ ω, cons_geneMean (fun H len z => treePatternProb H len π Q z)
      S ρ w ω ∂sourcesLaw
    mean (toACBD (weight f g)) < mean (weight f g) ∧
    mean (toACBD (weight f g)) = mean (toADBC (weight f g)) := by
  obtain ⟨B, hB⟩ := bounded f g
  have h := cons_prop1_four (cons_isPulley_site hrev) (symmetric f g)
    (gap_zero π Q rate f g) (visible_gap_pos hπ hQ hv rate) (hasGap π hf hg) hB
    (fun _ _ hH hlen => cons_siteLaw_prob (a := 0) (b := 1) (c := 2) (d := 3)
      (by decide) (by decide) hQ hrev (fun i => (hπ i).le) hπ₁ hH hlen)
    (cons_measurable_siteLaw π Q) hS hx hρ
  exact h.2.2.2

end CasterGTR.Repeated
