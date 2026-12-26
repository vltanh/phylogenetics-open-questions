module
public import RandomTreeDistance.Moments
public import RandomTreeDistance.Tilt
public import RandomTreeDistance.Space
public import RandomTreeDistance.Profile
public import RandomTreeDistance.Accuracy
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RandomTreeDistance
open Finset Filter
open scoped Classical

private lemma get_predicate {X : Type} {p : X → Prop} (dp : DecidablePred p) {ω : X}
    {s : Finset X} (h : ω ∈ @Finset.filter X p dp s) : p ω := by
  let _ := dp
  exact (mem_filter.mp h).2

theorem finiteSaturation {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (T : WeightedTree V) (k m : ℕ) (B : ℝ) (hk : 0 < k) (hm : 0 < m)
    (hB : 0 < B) (hbound : ∀ S ∈ T.splits, T.length S ≤ B)
    (hs : (2 * (m : ℝ) + 2) * (B + Real.log m + 1) ≤ T.diameter - Real.log k / 2) :
    T.allFiniteProbability k ≤ 486 / m := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have lm := Real.log_nonneg hm'
  have lk := Real.log_nonneg hk'
  let s := T.diameter - Real.log k / 2
  have hs' : s ≤ T.diameter := by unfold s; linarith
  have hq : B + Real.log m + 1 ≤ s / (2 * m + 2) := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact hs
  have half : B + Real.log m + 1 ≤ s / 2 := by
    unfold s
    nlinarith only [hs, mul_nonneg (Nat.cast_nonneg m) (by positivity : 0 ≤ B + Real.log m + 1)]
  obtain ⟨a,b,hd⟩ := T.diam_attained
  have hab : a ≠ b := by
    rintro rfl
    rw [T.dist_self] at hd
    linarith
  obtain ⟨u,hu⟩ := spacedLeaves T a b m B s hm hab hd hs' hB (by linarith) hbound
  have far (i : Fin m) : Real.log k / 2 + Real.log m + 1 ≤ T.distance (u i) b := by
    refine le_trans ?_ (hu i).2.2.1
    unfold s at *
    linarith
  let z (i : Fin m) (ω : T.EdgeSigns) := T.pairSign ω (u i) b
  have hmean (i : Fin m) : avg T.siteMass (z i) = Real.exp (-T.distance (u i) b) :=
    T.pair_mean _ _
  have hcross (i j : Fin m) :
      |avg T.siteMass (fun ω => z i ω * z j ω)| = Real.exp (-T.distance (u i) (u j)) := by
    simp only [z, T.pair_mult, T.pair_mean, abs_of_pos (Real.exp_pos _)]
  have inv : (1 : ℝ) / m = Real.exp (-Real.log m) := by
    rw [Real.exp_neg, Real.exp_log (by positivity), one_div]
  unfold WeightedTree.allFiniteProbability WeightedTree.sampleProbability
  refine simultaneousPositive T.site_law hm hk z (fun _ _ => T.pair_unit _ _ _)
    (fun i => (hmean i).symm ▸ (Real.exp_pos _).le) ?_ ?_ ?_ _ ?_
  · intro i
    have hklog : Real.sqrt k = Real.exp (Real.log k / 2) := by
      rw [← Real.log_sqrt (Nat.cast_nonneg _), Real.exp_log (by positivity)]
    rw [hmean i, hklog, ← Real.exp_add, inv, Real.exp_le_exp]
    linarith [far i]
  · intro i j
    rw [hcross, Real.exp_le_one_iff]
    exact neg_nonpos.mpr (T.dist_nonneg _ _)
  · intro i j hij
    rw [hcross, inv, Real.exp_le_exp]
    have hsep : s / (2 * m + 2) - B ≤ T.distance (u i) (u j) := (hu i).2.2.2 j hij
    linarith
  · intro ω hω i
    have hne : u i ≠ b := by
      intro h
      have hf := far i
      rw [h, T.dist_self] at hf
      linarith
    have hpos := get_predicate (fun _ => Classical.propDecidable _) hω (u i) b hne
    rw [WeightedTree.correlation, lt_div_iff₀ (by positivity), zero_mul] at hpos
    exact hpos

theorem farDiameterSaturation (B : ℝ) (hB : 0 < B) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ,
      ∀ (n : ℕ) (T : WeightedTree (Fin (n + 4))) (k : ℕ), 0 < k →
        (∀ S ∈ T.splits, T.length S ≤ B) → R ≤ T.diameter - Real.log k / 2 →
        T.allFiniteProbability k ≤ ε := by
  intro ε hε
  obtain ⟨m,hm⟩ := exists_nat_gt (486 / ε)
  have hm' : 0 < (m : ℝ) := lt_trans (by positivity) hm
  refine ⟨(2 * (m : ℝ) + 2) * (B + Real.log m + 1), fun n T k hk hb hs =>
    (finiteSaturation T k m B hk (by exact_mod_cast hm') hB hb hs).trans ?_⟩
  rw [div_le_iff₀ hm', mul_comm]
  exact ((div_lt_iff₀ hε).mp hm).le

theorem treeBounds (E : WeightedExperiment)
    (tree : ∀ n, 4 ≤ n → E.Model n → WeightedTree (Fin n)) (B : ℝ) (hB : 0 < B)
    (hm : E.treeModel B tree) : E.thresholdBounds := by
  obtain ⟨prob, pos, diam, meas, bd, small, model⟩ := hm
  refine ⟨prob, pos, diam, meas, bd, ?_, ?_⟩
  · intro ε hε
    obtain ⟨R,unif⟩ := farDiameterSaturation B hB ε hε
    refine ⟨max 1 R, ?_⟩
    intro n t k hk h
    by_cases hn : 4 ≤ n
    · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' hn
      obtain ⟨eq,bnd,ev⟩ := model _ hn t
      rw [eq] at h
      exact ((ev k hk).2).trans (unif l _ k hk (fun _ hs => (bnd _ hs).2)
        ((le_max_right _ _).trans h))
    · rw [small _ _ (by omega)] at h
      linarith [le_max_left 1 R, Real.log_nonneg (show (1 : ℝ) ≤ k by exact_mod_cast hk)]
  · intro n t k hn hk
    obtain ⟨eq,_,ev⟩ := model n hn t
    rw [eq]
    simpa only [Fintype.card_fin] using
      (diameterFloor (tree n hn t) k _).trans (ev k hk).1

end RandomTreeDistance
