import TKFConvergence.Defs

namespace TKFConvergence

open scoped BigOperators

theorem featureMass_add (c d : Counts) :
    featureMass (restrictCounts (c + d)) =
      featureMass (restrictCounts c) + featureMass (restrictCounts d) := by
  simp [featureMass, restrictCounts, Fin.sum_univ_succ]
  omega

theorem featureMass_tail (n : ℕ) :
    featureMass (restrictCounts (tailCount n)) = 0 := by
  simp [featureMass, restrictCounts, tailCount, Fin.sum_univ_succ]

theorem block_consumption (b : Block) :
    featureMass (restrictCounts b.counts) + b.counts 6 = 1 ∧
    featureMass (restrictCounts b.counts) + b.counts 7 = b.output.length := by
  cases b with
  | kept a b tail =>
      fin_cases a <;> fin_cases b <;>
        simp [featureMass, restrictCounts, Block.counts, Block.atom, Block.tail,
          Block.output, oneCount, tailCount, Fin.sum_univ_succ] <;> omega
  | extinct a =>
      simp [featureMass, restrictCounts, Block.counts, Block.atom, Block.tail,
        Block.output, oneCount, tailCount, Fin.sum_univ_succ]
  | replaced a b tail =>
      simp [featureMass, restrictCounts, Block.counts, Block.atom, Block.tail,
        Block.output, oneCount, tailCount, Fin.sum_univ_succ] <;> omega

theorem blockCounts_consumption (bs : List Block) :
    featureMass (restrictCounts (blockCounts bs)) + blockCounts bs 6 = bs.length ∧
    featureMass (restrictCounts (blockCounts bs)) + blockCounts bs 7 =
      (outputs bs).length := by
  induction bs with
  | nil =>
      have hzero : restrictCounts (0 : Counts) = 0 := by
        funext i
        fin_cases i <;> rfl
      simp [blockCounts, outputs, featureMass, hzero]
  | cons b bs ih =>
      have hb := block_consumption b
      simp only [blockCounts, featureMass_add, Pi.add_apply, List.length_cons,
        outputs, List.length_append]
      constructor <;> omega

/-- Every paired head or replacement head consumes one letter from each word. -/
theorem history_consumption (h : History) :
    featureMass h.feature + h.counts 6 = h.source.length ∧
    featureMass h.feature + h.counts 7 = h.output.length := by
  have hb := blockCounts_consumption h.blocks
  simp only [History.feature, History.counts, featureMass_add, featureMass_tail,
    Pi.add_apply, tailCount, show (6 : Fin 8) ≠ 7 by decide, if_false,
    if_true, zero_add, History.source, List.length_map, History.output,
    List.length_append]
  constructor <;> omega

theorem history_feature_budget (h : History) :
    featureMass h.feature ≤ min h.source.length h.output.length := by
  have hlen := history_consumption h
  exact le_min (by omega) (by omega)

theorem feature_coordinate_le (h : History) (i : Fin 6) :
    h.feature i ≤ min h.source.length h.output.length := by
  exact (Finset.single_le_sum (fun j _ => Nat.zero_le (h.feature j))
    (Finset.mem_univ i)).trans (history_feature_budget h)

/-- The two omitted counts are recovered from the observed lengths. -/
theorem counts_recovered (h : History) :
    liftedCounts h.source.length h.output.length h.feature = h.counts := by
  have hc := history_consumption h
  have hsource : h.source.length - featureMass h.feature = h.counts 6 := by omega
  have houtput : h.output.length - featureMass h.feature = h.counts 7 := by omega
  funext i
  fin_cases i <;> first | exact hsource | exact houtput | rfl

theorem monomial_add (w : Fin 8 → ℝ) (c d : Counts) :
    monomial w (c + d) = monomial w c * monomial w d := by
  simp [monomial, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

theorem monomial_one (w : Fin 8 → ℝ) (j : Fin 8) :
    monomial w (oneCount j) = w j := by
  classical
  simp [monomial, oneCount]

theorem monomial_tail (w : Fin 8 → ℝ) (n : ℕ) :
    monomial w (tailCount n) = w 7 ^ n := by
  classical
  simp [monomial, tailCount]

theorem f81_factor (pi : Letter → ℝ) (z : ℝ) (a b : Letter)
    (hb : pi b ≠ 0) :
    f81 pi z a b = pi b * (if a = b then 1 - z + z / pi b else 1 - z) := by
  by_cases h : a = b
  · simp only [f81, h, if_true]
    field_simp [hb]
    <;> ring
  · simp [f81, h]
    <;> ring

theorem kept_atom_weight (p : Parameters) (a b : Letter) (tail : List Letter) :
    atomWeights p (Block.atom (.kept a b tail)) =
      p.indel.homology * (if a = b then 1 - p.z + p.z / p.pi b else 1 - p.z) := by
  by_cases h : a = b
  · subst a
    fin_cases b <;> simp [Block.atom, atomWeights]
  · simp [Block.atom, atomWeights, h]

theorem wordMass_append (pi : Letter → ℝ) (x y : List Letter) :
    wordMass pi (x ++ y) = wordMass pi x * wordMass pi y := by
  simp [wordMass, List.map_append, List.prod_append]

theorem rawBlock_factor (p : Parameters) (hp : ∀ a, p.pi a ≠ 0) (b : Block) :
    rawBlock p b =
      p.pi b.source * wordMass p.pi b.output * monomial (atomWeights p) b.counts := by
  have hbirth : atomWeights p 7 = p.indel.birth := rfl
  rw [Block.counts, monomial_add, monomial_one, monomial_tail, hbirth]
  cases b with
  | kept a b tail =>
      rw [kept_atom_weight, rawBlock, f81_factor p.pi p.z a b (hp b)]
      simp only [Block.source, Block.output, Block.tail, tailMass,
        wordMass, List.map_cons, List.prod_cons, atomWeights, Matrix.cons_val_succ,
        Matrix.cons_val_zero]
      ring
  | extinct a =>
      simp [rawBlock, Block.source, Block.output, Block.tail, Block.atom,
        atomWeights, wordMass]
  | replaced a b tail =>
      have hatom : atomWeights p (Block.atom (.replaced a b tail)) = p.indel.replacement := rfl
      rw [hatom]
      simp only [rawBlock, Block.source, Block.output, Block.tail, tailMass,
        wordMass, List.map_cons, List.prod_cons]
      ring

theorem rawBlocks_factor (p : Parameters) (hp : ∀ a, p.pi a ≠ 0) (bs : List Block) :
    rawBlocks p bs = wordMass p.pi (bs.map Block.source) *
      wordMass p.pi (outputs bs) * monomial (atomWeights p) (blockCounts bs) := by
  induction bs with
  | nil => simp [rawBlocks, outputs, blockCounts, wordMass, monomial]
  | cons b bs ih =>
      rw [rawBlocks, rawBlock_factor p hp, ih, blockCounts, monomial_add,
        outputs, wordMass_append]
      simp only [List.map_cons, wordMass, List.prod_cons, List.map_cons]
      ring

/-- Literal ancestral-link products equal their feature monomial. -/
theorem raw_grouped (rho : ℝ) (p : Parameters) (hp : ∀ a, p.pi a ≠ 0)
    (h : History) :
    rawLikelihood rho p h =
      groupedLikelihood rho p h.source h.output h.counts := by
  unfold rawLikelihood groupedLikelihood
  have hbirth : atomWeights p 7 = p.indel.birth := rfl
  rw [rawBlocks_factor p hp, History.counts, monomial_add, monomial_tail, hbirth]
  simp only [History.output, wordMass_append, History.source, tailMass,
    atomWeights, Matrix.cons_val_succ, Matrix.cons_val_zero]
  ring

/-- The central model bridge: six counts suffice for every observed pair. -/
theorem raw_feature (rho : ℝ) (p : Parameters) (hp : ∀ a, p.pi a ≠ 0)
    (h : History) :
    rawLikelihood rho p h = featureLikelihood rho p h.source h.output h.feature := by
  rw [raw_grouped rho p hp h]
  unfold featureLikelihood
  rw [counts_recovered]

theorem equal_features_equal_likelihood (rho : ℝ) (p : Parameters)
    (hp : ∀ a, p.pi a ≠ 0) {x y : List Letter} {h k : History}
    (hh : Fits x y h) (hk : Fits x y k) (hf : h.feature = k.feature) :
    rawLikelihood rho p h = rawLikelihood rho p k := by
  rw [raw_feature rho p hp h, raw_feature rho p hp k,
    hh.1, hh.2, hk.1, hk.2, hf]

/-- Under equal base frequencies the four identity classes coalesce. -/
theorem jc_feature_collapse (rho z : ℝ) (q : Indel) (x y : List Letter)
    (f : Feature) :
    featureLikelihood rho {pi := jcPi, z := z, indel := q} x y f =
      featureLikelihood rho {pi := jcPi, z := z, indel := q} x y
        (jcLift ![f 0 + f 1 + f 2 + f 3, f 4, f 5]) := by
  simp [featureLikelihood, groupedLikelihood, monomial, atomWeights, jcPi,
    liftedCounts, jcLift, featureMass, Fin.sum_univ_succ, Fin.prod_univ_succ,
    pow_add, Nat.add_assoc]
  ring <;> simp

theorem jc_feature_budget (h : History) :
    (∑ i, JcFeature h i) ≤ min h.source.length h.output.length := by
  have hh := history_feature_budget h
  simpa [JcFeature, featureMass, Fin.sum_univ_succ, Nat.add_assoc] using hh

end TKFConvergence
