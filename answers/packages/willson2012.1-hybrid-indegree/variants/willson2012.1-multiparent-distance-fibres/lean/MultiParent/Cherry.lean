module

public import MultiParent.TreeDefs
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
namespace MultiParent

noncomputable section

open scoped BigOperators

variable {I : Type*} [DecidableEq I]

omit [DecidableEq I] in
theorem overlap_symm (K : Core I) (h : TreeCore K) (i j : I) :
    overlap K i j = overlap K j i := by
  have hs : K.cross i j = K.cross j i := h.metric.symm i j
  unfold overlap
  rw [hs, add_comm]

omit [DecidableEq I] in
theorem overlap_nonneg (K : Core I) (h : TreeCore K) (i j : I) :
    0 ≤ overlap K i j := by
  have h0 : K.cross i j ≤ K.height i + K.height j := h.metric.outer i j
  unfold overlap
  linarith

omit [DecidableEq I] in
theorem overlap_le (K : Core I) (h : TreeCore K) (i j : I) :
    overlap K i j ≤ K.height i := by
  have h0 : K.height j ≤ K.height i + K.cross i j := h.metric.side i j
  unfold overlap
  linarith

theorem cherry_exists (K : Core I) (S : Finset I) (u v : I)
    (hu : u ∈ S) (hv : v ∈ S) (hne : u ≠ v) :
    ∃ i j, Cherry K S i j := by
  let T := (S ×ˢ S).filter fun w => w.1 ≠ w.2
  have ht : T.Nonempty :=
    ⟨(u,v),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu,hv⟩,hne⟩⟩
  obtain ⟨⟨i,j⟩,hij,hh⟩ := Finset.exists_max_image T (fun w => overlap K w.1 w.2) ht
  obtain ⟨h,hn⟩ := Finset.mem_filter.mp hij
  obtain ⟨hi,hj⟩ := Finset.mem_product.mp h
  refine ⟨i,j,hi,hj,hn,?_⟩
  intro a ha b hb hab
  exact hh (a,b) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,hb⟩,hab⟩)

omit [DecidableEq I] in
theorem cherry_agree (K : Core I) (h : TreeCore K) (S : Finset I)
    (u v : I) (hc : Cherry K S u v) (k : I) (hk : k ∈ S) (hu : k ≠ u) (hv : k ≠ v) :
    overlap K k u = overlap K k v := by
  have h₁ := h.nested k u v hu hv hc.ne
  have h₂ := h.nested k v u hv hu (Ne.symm hc.ne)
  rw [min_eq_left (hc.top k hk u hc.left hu)] at h₁
  rw [overlap_symm K h v u, min_eq_left (hc.top k hk v hc.right hv)] at h₂
  exact le_antisymm h₁ h₂

theorem coalesce_sum (S : Finset I) (u v : I) (hu : u ∈ S) (hv : v ∈ S)
    (hne : u ≠ v) (z f : I → ℝ) :
    (∑ j ∈ S.erase v, f j * coalesce z u v j) =
      (∑ j ∈ S, f j * z j) + (f u - f v) * z v := by
  have hum : u ∈ S.erase v := Finset.mem_erase.mpr ⟨hne,hu⟩
  simp only [coalesce, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib,
    Finset.sum_ite_eq', hum, ↓reduceIte]
  rw [Finset.sum_erase_eq_sub hv]
  ring

theorem coalesce_total (S : Finset I) (u v : I) (hu : u ∈ S) (hv : v ∈ S)
    (hne : u ≠ v) (z : I → ℝ) :
    (∑ j ∈ S.erase v, coalesce z u v j) = ∑ j ∈ S, z j := by
  simpa using coalesce_sum S u v hu hv hne z (fun _ => 1)

theorem coalesce_outside (K : Core I) (h : TreeCore K) (S : Finset I)
    (u v : I) (hc : Cherry K S u v) (z : I → ℝ) (k : I) (hk : k ∈ S.erase v)
    (hu : k ≠ u) (hs : supporting K (S.erase v) (coalesce z u v) k) :
    0 < coalesce z u v k → 0 < z k ∧ supporting K S z k := by
  intro hz
  obtain ⟨hv,hk'⟩ := Finset.mem_erase.mp hk
  refine ⟨by simpa [coalesce,hu] using hz,?_⟩
  intro d hd hm
  have hi := hs d hd (fun j hj => hm j (Finset.mem_erase.mp hj).2)
  rw [coalesce_sum S u v hc.left hc.right hc.ne] at hi
  have he : row K k d u = row K k d v := by
    simp only [row,ite_eq_right (Ne.symm hu),ite_eq_right (Ne.symm hv)]
    exact cherry_agree K h S u v hc k hk' hu hv
  simpa [he] using hi

theorem cherry_rows (K : Core I) (h : TreeCore K) (S : Finset I)
    (u v : I) (hc : Cherry K S u v) (j : I) (hj : j ∈ S) :
    row K u (overlap K u v) j = row K v (overlap K u v) j := by
  by_cases hju : j = u
  · subst j
    simp [row, hc.ne, overlap_symm K h v u]
  by_cases hjv : j = v
  · subst j
    simp [row, Ne.symm hc.ne]
  simp only [row, ite_eq_right hju, ite_eq_right hjv]
  rw [overlap_symm K h u j, overlap_symm K h v j]
  exact cherry_agree K h S u v hc j hj hju hjv

theorem diagonal_shift (K : Core I) (S : Finset I) (i : I) (hi : i ∈ S)
    (z : I → ℝ) (d e : ℝ) :
    (∑ j ∈ S, row K i e j * z j) = (∑ j ∈ S, row K i d j * z j) + (e - d) * z i := by
  rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single i]
  · simp [row, sub_mul]
  · intro j _ hne
    simp [row,hne]
  · exact fun hn => False.elim (hn hi)

theorem coalesce_inside (K : Core I) (h : TreeCore K) (S : Finset I)
    (u v : I) (hc : Cherry K S u v) (z : I → ℝ)
    (hp : 0 < z u ∨ 0 < z v) (hs : supporting K (S.erase v) (coalesce z u v) u) :
    ∃ i ∈ S, 0 < z i ∧ supporting K S z i := by
  let m := overlap K u v
  have hm := hs m (overlap_nonneg K h u v)
    (fun j hj hne => hc.top u hc.left j (Finset.mem_erase.mp hj).2 (Ne.symm hne))
  rw [coalesce_sum S u v hc.left hc.right hc.ne] at hm
  have he : row K u m u = row K u m v := by simp [row, m, Ne.symm hc.ne]
  have hl : 0 ≤ ∑ j ∈ S, row K u m j * z j := by simpa only [he,sub_self,zero_mul,add_zero] using hm
  have hr : 0 ≤ ∑ j ∈ S, row K v m j * z j := by
    convert hl using 1
    exact Finset.sum_congr rfl fun j hj => by rw [← cherry_rows K h S u v hc j hj]
  rcases hp with hpu|hpv
  · refine ⟨u,hc.left,hpu,?_⟩
    intro d _ hd
    rw [diagonal_shift K S u hc.left z m d]
    exact add_nonneg hl (mul_nonneg (sub_nonneg.mpr (hd v hc.right (Ne.symm hc.ne))) hpu.le)
  · refine ⟨v,hc.right,hpv,?_⟩
    intro d _ hd
    have hb := hd u hc.left hc.ne
    rw [overlap_symm K h v u] at hb
    rw [diagonal_shift K S v hc.right z m d]
    exact add_nonneg hr (mul_nonneg (sub_nonneg.mpr hb) hpv.le)

omit [DecidableEq I] in
theorem no_positive (S : Finset I) (z : I → ℝ)
    (hs : 0 ≤ ∑ j ∈ S, z j) (hp : ¬ ∃ j ∈ S, 0 < z j) :
    ∀ j ∈ S, z j = 0 := by
  have hn : ∀ j ∈ S, z j ≤ 0 := fun j hj => le_of_not_gt fun h => hp ⟨j,hj,h⟩
  have he : (∑ j ∈ S, z j) = ∑ _ ∈ S, (0 : ℝ) :=
    le_antisymm (Finset.sum_le_sum hn) (by simpa using hs)
  exact (Finset.sum_eq_sum_iff_of_le hn).mp he

/-- For a signed load of nonnegative total, some positively loaded leaf
has a nonnegative row sum at every admissible diagonal value. -/
theorem supporting_leaf (K : Core I) (h : TreeCore K) (S : Finset I)
    (z : I → ℝ) (hs : 0 ≤ ∑ j ∈ S, z j) (hp : ∃ j ∈ S, 0 < z j) :
    ∃ i ∈ S, 0 < z i ∧ supporting K S z i := by
  induction S using Finset.strongInductionOn generalizing z with
  | _ S ih =>
    obtain ⟨i,hi,hzi⟩ := hp
    by_cases ht : ∃ j ∈ S, i ≠ j
    · obtain ⟨j,hj,hij⟩ := ht
      obtain ⟨u,v,hc⟩ := cherry_exists K S i j hi hj hij
      have hw : 0 ≤ ∑ k ∈ S.erase v, coalesce z u v k :=
        (coalesce_total S u v hc.left hc.right hc.ne z).symm ▸ hs
      by_cases hz : ∃ k ∈ S.erase v, 0 < coalesce z u v k
      · obtain ⟨k,hk,hpos,hsup⟩ := ih _ (Finset.erase_ssubset hc.right) _ hw hz
        by_cases he : k = u
        · subst k
          apply coalesce_inside K h S u v hc z _ hsup
          simp only [coalesce, ↓reduceIte] at hpos
          by_cases hu : 0 < z u
          · exact Or.inl hu
          · exact Or.inr (by linarith)
        · exact ⟨k,(Finset.mem_erase.mp hk).2,coalesce_outside K h S u v hc z k hk he hsup hpos⟩
      · have he := no_positive _ _ hw hz
        have hpos : 0 < z u ∨ 0 < z v := by
          by_cases hu : i = u
          · exact Or.inl (hu ▸ hzi)
          by_cases hv : i = v
          · exact Or.inr (hv ▸ hzi)
          have heq := he i (Finset.mem_erase.mpr ⟨hv,hi⟩)
          simp [coalesce,hu] at heq
          exact False.elim (hzi.ne' heq)
        apply coalesce_inside K h S u v hc z hpos
        intro d _ _
        exact Finset.sum_nonneg fun k hk => by simp [he k hk]
    · refine ⟨i,hi,hzi,?_⟩
      intro d hd _
      apply Finset.sum_nonneg
      intro j hj
      have he : i = j := Classical.byContradiction (fun hn => ht ⟨j,hj,hn⟩)
      subst j
      simpa [row] using mul_nonneg hd hzi.le

end

end MultiParent
