module

public import LevelTwoWern.PoolingDefs
import Mathlib.Tactic

@[expose] public noncomputable section

namespace LevelTwoWern

open Finset Relation Matrix Filter Topology
open scoped Classical

/-- The intended pattern is independent of the borrowing choices. `lem:terminal` -/
theorem terminal_pattern (N : Network) (v : Valid N) (h : History) (b : TipPattern N) :
    observed N h (tipGains N b) = b := by
  funext x
  apply Bool.eq_iff_iff.mpr
  rw [observed, decide_eq_true_iff]
  constructor
  · rintro ⟨e, g, _, p⟩
    unfold tipGains at g
    split at g
    next m =>
      rcases p.cases_head with eq | ⟨z, s, _⟩
      · exact (congrArg b (Subtype.ext eq)).symm.trans g
      rcases s with ⟨a, _⟩ | ⟨c, hc, ⟨_, eq⟩ | ⟨_, eq⟩⟩
      · have hp : (e.val.2, z) ∈ N.genetic.filter (fun u => u.1 = e.val.2) :=
          mem_filter.mpr ⟨a,rfl⟩
        exact ((card_pos.mpr ⟨_, hp⟩).ne' (v.2.2.2.2.2.2.2.2.1 _ m)).elim
      · subst c
        exact ((v.2.2.2.1 _ hc).1 m).elim
      · subst c
        exact ((v.2.2.2.1 _ hc).2.1 m).elim
    next => contradiction
  · intro g
    obtain ⟨y, hy, _⟩ := v.2.2.2.2.2.2.1 _ (v.2.1 x.property)
    refine ⟨⟨(y, x.val), hy⟩, ?_, .inl ⟨hy, ?_⟩, .refl⟩
    · simpa [tipGains, x.property] using g
    · rintro ⟨c, hc, ⟨_, eq⟩|⟨_, eq⟩⟩
      · exact (v.2.2.2.1 c hc).2.1 (eq ▸ x.property : c.2 ∈ N.leaves)
      · exact (v.2.2.2.1 c hc).1 (eq ▸ x.property : c.1 ∈ N.leaves)

variable {H : Type} [Fintype H]

lemma edge_mass (N : Network) (δ : ℝ) (b : TipPattern N) :
    ∑ z, edgeLaw N δ b z = 1 := by
  let f (e : N.genetic) (x : Bool) := if x = tipGains N b e then 1-δ else δ
  change ∑ z : Gains N, ∏ e, f e (z e) = (1:ℝ)
  rw [← Fintype.prod_sum (κ := fun _ => Bool) f]
  apply prod_eq_one
  intro e _
  cases he : tipGains N b e <;> simp [f, he]

lemma edge_at_zero (N : Network) (z : Gains N) (b : TipPattern N) :
    edgeLaw N 0 b z = if z = tipGains N b then 1 else 0 := by
  split
  next h => simp [edgeLaw,h]
  next h =>
    obtain ⟨e,he⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ e) (ite_eq_right he)

lemma column_sum (N : Network) (route : H → History) (w : H → ℝ) (hw : ∑ i, w i = 1)
    (δ : ℝ) (b : TipPattern N) : ∑ a, binaryChannel N route w δ a b = 1 := by
  simp only [binaryChannel, Matrix.of_apply]
  rw [sum_comm, ← hw]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum, sum_comm]
  simp [edge_mass]

lemma channel_at_zero (N : Network) (v : Valid N) (route : H → History) (w : H → ℝ)
    (hw : ∑ i, w i = 1) : binaryChannel N route w 0 = 1 := by
  ext a b
  simp only [binaryChannel, Matrix.of_apply, Matrix.one_apply]
  have t (i : H) : (∑ z : Gains N, if observed N (route i) z = a then edgeLaw N 0 b z else 0) =
      if a = b then 1 else 0 := by
    rw [sum_eq_single (tipGains N b)]
    · simp [terminal_pattern N v, edge_at_zero, eq_comm]
    · intro z _ h
      simp [edge_at_zero, h]
    · simp
  simp_rw [t, ← sum_mul, hw, one_mul]

lemma channel_continuous (N : Network) (route : H → History) (w : H → ℝ) :
    Continuous (binaryChannel N route w) := by
  apply continuous_matrix
  intro a b
  simp only [binaryChannel, Matrix.of_apply]
  refine continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_finsetSum _ fun z _ => ?_)
  by_cases g : observed N (route i) z = a
  · simp only [g, ↓reduceIte, edgeLaw]
    apply continuous_finsetProd
    intro e _
    split <;> fun_prop
  · simp only [g, ↓reduceIte]
    exact continuous_const

/-- A continuous matrix with unit column sums through the identity has positive
inverse images of each interior law near the origin. `lem:channel` -/
theorem channel_inverse {X : Type} [Fintype X] [DecidableEq X] (A : ℝ → Matrix X X ℝ)
    (hc : Continuous A) (h0 : A 0 = 1) (hs : ∀ d b, ∑ a, A d a b = 1)
    (p : X → ℝ) (hp : ∀ x, 0 < p x) (hn : ∑ x, p x = 1) :
    ∀ᶠ d in 𝓝 (0:ℝ), ∃ q : X → ℝ, (∀ x, 0 < q x) ∧ ∑ x, q x = 1 ∧ A d *ᵥ q = p := by
  have hd : (A 0).det ≠ 0 := by simp [h0]
  have hi : ContinuousAt (fun d => (A d)⁻¹) 0 := by
    refine (continuousAt_matrix_inv (A 0) ?_).comp hc.continuousAt
    simpa only [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
      using (continuousAt_inv₀ hd : ContinuousAt Inv.inv (A 0).det)
  have pos : ∀ᶠ d in 𝓝 (0:ℝ), ∀ x, 0 < ((A d)⁻¹ *ᵥ p) x := by
    apply eventually_all.mpr
    intro x
    have ht : ContinuousAt (fun d => ((A d)⁻¹ *ᵥ p) x) 0 := by
      have hg : Continuous (fun M : Matrix X X ℝ => (M *ᵥ p) x) := by
        simp only [Matrix.mulVec, dotProduct]
        refine continuous_finsetSum _ fun y _ => ?_
        have c : Continuous (fun M : Matrix X X ℝ => M x y) := by fun_prop
        exact c.mul continuous_const
      exact hg.continuousAt.comp hi
    exact continuousAt_const.eventually_lt ht (by simpa [h0] using hp x)
  filter_upwards [pos, hc.matrix_det.continuousAt.eventually_ne hd] with d hq hd'
  let q := (A d)⁻¹ *ᵥ p
  have e : A d *ᵥ q = p := by
    rw [show q = (A d)⁻¹ *ᵥ p from rfl, mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (IsUnit.mk0 _ hd'), one_mulVec]
  refine ⟨q, hq, ?_, e⟩
  calc
    ∑ x, q x = ∑ x, ∑ y, A d y x * q x := by simp_rw [← sum_mul, hs, one_mul]
    _ = ∑ y, (A d *ᵥ q) y := sum_comm
    _ = 1 := by rw [e, hn]

/-- Every class gives positive probability to every pattern for interior error.
`lem:positive` -/
theorem positive_channel (N : Network) (v : Valid N) (route : H → History) (w : H → ℝ)
    (hw : (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1) (δ : ℝ) (hd : δ ∈ Set.Ioo (0:ℝ) 1)
    (b : TipPattern N) :
    (∑ a, binaryChannel N route w δ a b) = 1 ∧ ∀ a, 0 < binaryChannel N route w δ a b := by
  refine ⟨column_sum N route w hw.2 δ b, fun a => ?_⟩
  have pos (z : Gains N) : 0 < edgeLaw N δ b z := by
    apply prod_pos
    intro e _
    split
    · exact sub_pos.mpr hd.2
    · exact hd.1
  have lb (i : H) :
      edgeLaw N δ b (tipGains N a) ≤ ∑ z : Gains N,
        if observed N (route i) z = a then edgeLaw N δ b z else 0 := by
    have ne (z : Gains N) (_ : z ∈ @univ (Gains N) _) :
        0 ≤ if observed N (route i) z = a then edgeLaw N δ b z else 0 := by
      split
      · exact (pos z).le
      · exact le_rfl
    simpa only [terminal_pattern N v, ↓reduceIte] using
      single_le_sum ne (mem_univ (tipGains N a))
  have lo : 0 < ∑ i, w i * edgeLaw N δ b (tipGains N a) := by
    rw [← sum_mul, hw.2, one_mul]
    exact pos _
  exact lo.trans_le (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (lb i) (hw.1 i)))

/-- Every positive leaf law is realized by a mixture of irreversible characters
with strictly interior probabilities, fixed across histories within each class.
`thm:pooled` -/
theorem pooled_binary (N : Network) (v : Valid N) (route : H → History) (w : H → ℝ)
    (hw : (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1) (p : TipPattern N → ℝ)
    (hp : ∀ x, 0 < p x) (hn : ∑ x, p x = 1) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), δ ∈ Set.Ioo (0:ℝ) (1/2) ∧
      ∃ q : TipPattern N → ℝ, (∀ x, 0 < q x) ∧ ∑ x, q x = 1 ∧
        binaryChannel N route w δ *ᵥ q = p := by
  have he := channel_inverse _ (channel_continuous N route w)
    (channel_at_zero N v route w hw.2) (column_sum N route w hw.2) p hp hn
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
    (eventually_lt_nhds (show (0:ℝ) < 1/2 by norm_num)).filter_mono nhdsWithin_le_nhds]
    with d h hd h'
  exact ⟨⟨hd, h'⟩, h⟩

end LevelTwoWern
