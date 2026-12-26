module

public import ColumnReliability.Alignments
public import ColumnReliability.Laws

public section

open scoped BigOperators Classical

namespace ColumnReliability

variable {n : ℕ}

private def imageEdge (σ : Equiv.Perm (Fin n)) (e : Edge n) : Edge n :=
  ⟨(min (σ e.val.1) (σ e.val.2), max (σ e.val.1) (σ e.val.2)),
    min_lt_max.mpr (σ.injective.ne e.prop.ne)⟩

private theorem imageEdge_trans (σ τ : Equiv.Perm (Fin n)) (e : Edge n) :
    imageEdge τ (imageEdge σ e) = imageEdge (σ.trans τ) e := by
  apply Subtype.ext
  rcases le_total (σ e.val.1) (σ e.val.2) with h | h
  · simp [imageEdge, min_eq_left h, max_eq_right h]
  · simp [imageEdge, min_eq_right h, max_eq_left h, min_comm, max_comm]

private def edgePerm (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Edge n) where
  toFun := imageEdge σ
  invFun := imageEdge σ.symm
  left_inv e := by
    rw [imageEdge_trans, Equiv.self_trans_symm]
    exact Subtype.ext (by simp [imageEdge, min_eq_left e.prop.le, max_eq_right e.prop.le])
  right_inv e := by
    rw [imageEdge_trans, Equiv.symm_trans_self]
    exact Subtype.ext (by simp [imageEdge, min_eq_left e.prop.le, max_eq_right e.prop.le])

private noncomputable def relabel (P : Partition n) (σ : Equiv.Perm (Fin n)) : Partition n :=
  fiberPartition (fun i => P.val (σ i))

private theorem pairMatch_relabel (P : Partition n) (σ : Equiv.Perm (Fin n)) (e : Edge n) :
    pairMatch (relabel P σ) e = pairMatch P (edgePerm σ e) := by
  unfold pairMatch
  simp only [relabel, fiberPartition_iff]
  rcases le_total (σ e.val.1) (σ e.val.2) with h | h
  · simp [edgePerm, imageEdge, min_eq_left h, max_eq_right h]
  · simp [edgePerm, imageEdge, min_eq_right h, max_eq_left h, eq_comm]

private theorem count_relabel (P : Partition n) (σ : Equiv.Perm (Fin n)) : count (relabel P σ) = count P := by
  exact Fintype.sum_equiv (edgePerm σ) _ _ (pairMatch_relabel P σ)

private theorem exists_pair_perm (e f : Edge n) :
    ∃ σ : Equiv.Perm (Fin n), σ e.val.1 = f.val.1 ∧ σ e.val.2 = f.val.2 := by
  let start := Equiv.swap e.val.1 f.val.1
  have ha : start e.val.1 = f.val.1 := Equiv.swap_apply_left _ _
  have hb : start e.val.2 ≠ f.val.1 := by
    intro h
    rw [← ha] at h
    exact e.prop.ne (start.injective h.symm)
  let finish := Equiv.swap (start e.val.2) f.val.2
  refine ⟨start.trans finish, ?_, ?_⟩
  · change finish (start e.val.1) = f.val.1
    rw [ha]
    exact Equiv.swap_apply_of_ne_of_ne hb.symm f.prop.ne
  · exact Equiv.swap_apply_left _ _

private noncomputable def uniform (α : Type) [Fintype α] [Nonempty α] : Law α where
  weight := fun _ => (Fintype.card α : ℝ)⁻¹
  nonneg := fun _ => by positivity
  total := by
    have hc : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [nsmul_eq_mul, hc]

private theorem relabel_comp (P : Partition n) (e f : Edge n)
    (τ : Equiv.Perm (Fin n)) (ha : τ e.val.1 = f.val.1) (hb : τ e.val.2 = f.val.2)
    (σ : Equiv.Perm (Fin n)) : pairMatch (relabel P (τ.trans σ)) e = pairMatch (relabel P σ) f := by
  simp [pairMatch, relabel, fiberPartition_iff, ha, hb]

/-- Any attainable count has a common-marginal law supported entirely on that count. -/
theorem attainable_uniform_law (hn : 2 ≤ n) {x : ℕ} (hx : Attainable n x) :
    ∃ q : Law (Partition n), Compatible (fun _ : Edge n => (x : ℝ) / pairTotal n) q ∧
      ∀ t, expectation q (threshold t) = (if t ≤ (x : ℤ) then 1 else 0) := by
  classical
  obtain ⟨P, hx⟩ := hx
  let u := uniform (Equiv.Perm (Fin n))
  let q := pushLaw (relabel P) u
  have hconstant (e f : Edge n) : marginals q e = marginals q f := by
    obtain ⟨τ, ha, hb⟩ := exists_pair_perm e f
    change expectation (pushLaw (relabel P) u) (fun R => pairMatch R e) =
      expectation (pushLaw (relabel P) u) (fun R => pairMatch R f)
    rw [expect_pushLaw, expect_pushLaw]
    simp only [Function.comp_apply, expectation, u, uniform]
    let perm : Equiv.Perm (Equiv.Perm (Fin n)) := Equiv.mulRight τ⁻¹
    apply Fintype.sum_equiv perm
    intro σ
    have h := relabel_comp P e f τ ha hb (perm σ)
    have hh : τ.trans (perm σ) = σ := by
      change perm σ * τ = σ
      change (σ * τ⁻¹) * τ = σ
      simp [mul_assoc]
    rw [hh] at h
    simp [h]
  have e0 : Edge n := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by change (0 : ℕ) < 1; omega⟩
  have hmean : expectation q (fun R => count R) = x := by
    rw [expect_pushLaw]
    simp only [Function.comp_apply, count_relabel, hx, expectation, ← Finset.sum_mul, u.total, one_mul]
  have hall : Compatible (fun _ : Edge n => marginals q e0) q := fun e => hconstant e e0
  have hlinear : (x : ℝ) = (pairTotal n : ℝ) * marginals q e0 := by
    rw [← hmean, pair_count_expectation _ q hall]
    simp [edge_card, nsmul_eq_mul]
  have hm : 0 < (pairTotal n : ℝ) := by exact_mod_cast Nat.choose_pos hn
  refine ⟨q, fun e => ?_, fun t => ?_⟩
  · rw [hconstant e e0]
    apply (eq_div_iff hm.ne').2
    linarith [mul_comm (pairTotal n : ℝ) (marginals q e0)]
  · rw [expect_pushLaw]
    simp only [Function.comp_apply, threshold, count_relabel, hx, expectation, ← Finset.sum_mul, u.total, one_mul]

end ColumnReliability
