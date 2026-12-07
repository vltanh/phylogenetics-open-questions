module

public import ColumnNormalization.TreeDefs
public import ColumnNormalization.WordLaw

@[expose] public noncomputable section
open scoped BigOperators Classical

namespace ColumnNormalization

variable {α β γ : Type*}

theorem sum_separable [Fintype β] [Fintype γ] (f : β → ℝ) (g : γ → ℝ) :
    (∑ x : β × γ, f x.1 * g x.2) = (∑ x, f x) * (∑ y, g y) := by
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]

theorem sum_mixture [Fintype α] [Fintype β] (v : α → ℝ) (r : α → β → ℝ)
    (c : ℝ) (hr : ∀ a, ∑ u, r a u = c) :
    (∑ u, ∑ a, v a * r a u) = (∑ a, v a) * c := by
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hr]
  rw [← Finset.sum_mul]

theorem inherited_nonneg [Fintype α] (t : InsertionTree α) (ht : TreeValid t)
    (i : α) (u : TreeColumn t) : 0 ≤ inheritedColumn t i u := by
  induction t generalizing i with
  | leaf => simp only [inheritedColumn]; split_ifs <;> norm_num
  | fork e f l r ihl ihr =>
      obtain ⟨he, hf, hl, hr⟩ := ht
      exact mul_nonneg
        (mul_nonneg (sub_nonneg.mpr he.1.2.le)
          (Finset.sum_nonneg (fun j _ => mul_nonneg (he.2.1 i j) (ihl hl j u.1))))
        (mul_nonneg (sub_nonneg.mpr hf.1.2.le)
          (Finset.sum_nonneg (fun j _ => mul_nonneg (hf.2.1 i j) (ihr hr j u.2))))

theorem born_nonneg [Fintype α] (t : InsertionTree α) (ht : TreeValid t)
    (u : TreeColumn t) : 0 ≤ bornColumn t u := by
  induction t with
  | leaf => exact le_rfl
  | fork e f l r ihl ihr =>
      obtain ⟨he, hf, hl, hr⟩ := ht
      have hu : 0 ≤ (if u.1 = treeGap l then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      have hv : 0 ≤ (if u.2 = treeGap r then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      exact add_nonneg
        (mul_nonneg (add_nonneg
          (mul_nonneg he.1.1 (Finset.sum_nonneg (fun j _ =>
            mul_nonneg (he.2.2.2.1 j) (inherited_nonneg l hl j u.1)))) (ihl hl u.1)) hv)
        (mul_nonneg hu (add_nonneg
          (mul_nonneg hf.1.1 (Finset.sum_nonneg (fun j _ =>
            mul_nonneg (hf.2.2.2.1 j) (inherited_nonneg r hr j u.2)))) (ihr hr u.2)))

theorem inherited_gap [Fintype α] (t : InsertionTree α) (i : α) :
    inheritedColumn t i (treeGap t) = 0 := by
  induction t generalizing i with
  | leaf => simp [treeGap, inheritedColumn]
  | fork e f l r ihl ihr => simp [treeGap, inheritedColumn, ihl, ihr]

theorem born_gap [Fintype α] (t : InsertionTree α) : bornColumn t (treeGap t) = 0 := by
  induction t with
  | leaf => rfl
  | fork e f l r ihl ihr => simp [treeGap, bornColumn, inherited_gap, ihl, ihr]

theorem inherited_sum [Fintype α] (t : InsertionTree α) (ht : TreeValid t) (i : α) :
    (∑ u, inheritedColumn t i u) = ancestralMass t := by
  induction t generalizing i with
  | leaf =>
      have eq := @Finset.sum_ite_eq' (TreeColumn (.leaf : InsertionTree α)) ℝ _
        (fun a b => Classical.propDecidable (a = b)) Finset.univ (some i) (fun _ => 1)
      simp only [inheritedColumn, ancestralMass]
      refine eq.trans ?_
      split
      · rfl
      · rename_i notMem
        exact (notMem (Finset.mem_univ _)).elim
  | fork e f l r ihl ihr =>
      obtain ⟨he, hf, hl, hr⟩ := ht
      have hleft : (∑ u, (1 - e.xi) * ∑ j, e.transition i j * inheritedColumn l j u) =
          (1 - e.xi) * ancestralMass l := by
        rw [← Finset.mul_sum, sum_mixture _ _ _ (ihl hl), he.2.2.1 i, one_mul]
      have hright : (∑ u, (1 - f.xi) * ∑ j, f.transition i j * inheritedColumn r j u) =
          (1 - f.xi) * ancestralMass r := by
        rw [← Finset.mul_sum, sum_mixture _ _ _ (ihr hr), hf.2.2.1 i, one_mul]
      change (∑ u : TreeColumn l × TreeColumn r,
        ((1 - e.xi) * ∑ j, e.transition i j * inheritedColumn l j u.1) *
        ((1 - f.xi) * ∑ j, f.transition i j * inheritedColumn r j u.2)) = _
      rw [sum_separable
        (fun u : TreeColumn l => (1 - e.xi) * ∑ j, e.transition i j * inheritedColumn l j u)
        (fun v : TreeColumn r => (1 - f.xi) * ∑ j, f.transition i j * inheritedColumn r j v)]
      rw [hleft, hright]
      rfl

theorem born_sum [Fintype α] (t : InsertionTree α) (ht : TreeValid t) :
    (∑ u, bornColumn t u) = insertionMass t := by
  induction t with
  | leaf => simp [bornColumn, insertionMass]
  | fork e f l r ihl ihr =>
      obtain ⟨he, hf, hl, hr⟩ := ht
      have hleft : (∑ u, (e.xi * (∑ j, e.inserted j * inheritedColumn l j u) + bornColumn l u)) =
          e.xi * ancestralMass l + insertionMass l := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum,
          sum_mixture _ _ _ (inherited_sum l hl), he.2.2.2.2, one_mul, ihl hl]
      have hright : (∑ u, (f.xi * (∑ j, f.inserted j * inheritedColumn r j u) + bornColumn r u)) =
          f.xi * ancestralMass r + insertionMass r := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum,
          sum_mixture _ _ _ (inherited_sum r hr), hf.2.2.2.2, one_mul, ihr hr]
      change (∑ u : TreeColumn l × TreeColumn r,
        ((e.xi * (∑ j, e.inserted j * inheritedColumn l j u.1) + bornColumn l u.1) *
          (if u.2 = treeGap r then 1 else 0) +
        (if u.1 = treeGap l then 1 else 0) *
          (f.xi * (∑ j, f.inserted j * inheritedColumn r j u.2) + bornColumn r u.2))) = _
      rw [Finset.sum_add_distrib,
        sum_separable
          (fun u : TreeColumn l => e.xi * (∑ j, e.inserted j * inheritedColumn l j u) + bornColumn l u)
          (fun v : TreeColumn r => if v = treeGap r then 1 else 0),
        sum_separable
          (fun u : TreeColumn l => if u = treeGap l then 1 else 0)
          (fun v : TreeColumn r => f.xi * (∑ j, f.inserted j * inheritedColumn r j v) + bornColumn r v),
        hleft, hright]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_one, one_mul]
      dsimp [insertionMass]
      ring

theorem tree_column_sum [Fintype α] (t : InsertionTree α) (ht : TreeValid t)
    (p : ℝ) (pi : α → ℝ) (hpi : (∑ i, pi i) = 1) :
    columnMass (treeColumnWeight p pi t) = p * ancestralMass t + insertionMass t := by
  unfold columnMass treeColumnWeight
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_mixture _ _ _ (inherited_sum t ht), hpi, one_mul, born_sum t ht]

theorem tree_column_nonneg [Fintype α] (t : InsertionTree α) (ht : TreeValid t)
    (p : ℝ) (hp : 0 ≤ p) (pi : α → ℝ) (hpi : ∀ i, 0 ≤ pi i) (u : TreeColumn t) :
    0 ≤ treeColumnWeight p pi t u :=
  add_nonneg (mul_nonneg hp (Finset.sum_nonneg (fun i _ =>
    mul_nonneg (hpi i) (inherited_nonneg t ht i u)))) (born_nonneg t ht u)

theorem tree_column_gap [Fintype α] (t : InsertionTree α) (p : ℝ) (pi : α → ℝ) :
    treeColumnWeight p pi t (treeGap t) = 0 := by
  simp [treeColumnWeight, inherited_gap, born_gap]

end ColumnNormalization
