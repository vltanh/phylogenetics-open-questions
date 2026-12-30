module

public import Bicomb.Branching
public import Bicomb.GrowthGeometry

@[expose] public noncomputable section

namespace Bicomb

open scoped Classical

variable {p : Law} {x s : Labels}

/-- A statistic exceeding a level in mean exceeds it on some tree of positive mass. -/
theorem above_mean_bound (hp : ProbabilityLaw p) (hx : x.Nonempty)
    (f : Hierarchy → ℝ) (z : ℝ) (hz : z < expect p x f) :
    ∃ h, 0 < p x h ∧ Binary x h ∧ z < f h := by
  by_contra! h
  have a : (∑ u ∈ x.powerset.powerset, p x u) = 1 := by
    simpa only [mass, ite_true] using (hp _ hx).2.2
  apply hz.not_ge
  calc
    _ ≤ ∑ u ∈ x.powerset.powerset, p x u * z := by
      refine Finset.sum_le_sum fun u _ => ?_
      rcases ((hp x hx).1 u).eq_or_lt with h₀ | h₀
      · rw [← h₀,zero_mul,zero_mul]
      have hb : Binary x u := by_contra fun hn => h₀.ne' ((hp x hx).2.1 u hn)
      exact mul_le_mul_of_nonneg_left (h u h₀ hb) h₀.le
    _ = z := by rw [← Finset.sum_mul, a, one_mul]

theorem giraffe_relabel (he : Exchangeable p) {y : ℕ} (hy : y ∉ quartetLabels) :
    p (insert y quartetLabels) (giraffeAt y) = p fiveLabels giraffe := by
  have h0 : y ≠ 0 := by rintro rfl; exact hy (by decide)
  have h1 : y ≠ 1 := by rintro rfl; exact hy (by decide)
  have h2 : y ≠ 2 := by rintro rfl; exact hy (by decide)
  have h3 : y ≠ 3 := by rintro rfl; exact hy (by decide)
  have h := he fiveLabels (by decide) giraffe (Equiv.swap 4 y)
  rw [show fiveLabels = insert 4 quartetLabels by decide] at h
  simpa only [giraffeAt, giraffe, show fiveLabels = insert 4 quartetLabels by decide,
    balanced, quartetLabels, Finset.image_insert, Finset.image_singleton,
    Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (by decide : 0 ≠ (4:ℕ)) (Ne.symm h0),
    Equiv.swap_apply_of_ne_of_ne (by decide : 1 ≠ (4:ℕ)) (Ne.symm h1),
    Equiv.swap_apply_of_ne_of_ne (by decide : 2 ≠ (4:ℕ)) (Ne.symm h2),
    Equiv.swap_apply_of_ne_of_ne (by decide : 3 ≠ (4:ℕ)) (Ne.symm h3)] using h

theorem many_outside (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hg : 0 < p fiveLabels giraffe) (m : ℕ) (hm : 0 < m) :
    ∃ s : Labels, s.card = m ∧ Disjoint quartetLabels s ∧
      0 < mass p (quartetLabels ∪ s) (branchAt quartetLabels) := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((m : ℝ) / p fiveLabels giraffe)
  rw [div_lt_iff₀ hg] at hn
  let x := Finset.range (n + 4)
  let y := x \ quartetLabels
  have hx : x.Nonempty := Finset.card_pos.mp (by simp [x])
  have hq : quartetLabels ⊆ x := by
    intro a ha
    rw [Finset.mem_range]
    simp [quartetLabels] at ha
    omega
  have hsize : y.card = n := by
    rw [Finset.card_sdiff_of_subset hq, Finset.card_range, show quartetLabels.card = 4 by decide]
    omega
  let good := fun (a : ℕ) (h : Hierarchy) => restrictTree h (insert a quartetLabels) = giraffeAt a
  let count := fun h => ∑ a ∈ y, if good a h then (1 : ℝ) else 0
  have ex : expect p x count = n * p fiveLabels giraffe := by
    rw [expect_sum p x y (fun a h => if good a h then 1 else 0)]
    conv_rhs => rw [← hsize, ← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro a ha
    obtain ⟨ha, hna⟩ := Finset.mem_sdiff.mp ha
    have e := hs x (insert a quartetLabels) (by simp) (Finset.insert_subset ha hq) (giraffeAt a)
    rw [giraffe_relabel he hna] at e
    rw [← e]
    refine Finset.sum_congr rfl fun h _ => ?_
    by_cases h' : good a h <;> simp [good] at h' <;> simp [good,h']
  obtain ⟨h, hpos, hb, hbig⟩ := above_mean_bound hp hx count m (ex ▸ hn)
  unfold count at hbig
  rw [Finset.sum_boole] at hbig
  have big : m < (y.filter fun a => good a h).card := by exact_mod_cast hbig
  obtain ⟨s, hsub, hs'⟩ := Finset.exists_subset_card_eq big.le
  have hne : s.Nonempty := Finset.card_pos.mp (by omega)
  have hsub' : s ⊆ x \ quartetLabels := hsub.trans (Finset.filter_subset _ _)
  obtain ⟨hsx,hd⟩ := Finset.subset_sdiff.mp hsub'
  have hu : (quartetLabels ∪ s).Nonempty := Finset.union_nonempty.mpr (.inr hne)
  refine ⟨s,hs',hd.symm,(mass_pos_iff hp hu _).mpr ⟨restrictTree h (quartetLabels ∪ s),
    hpos.trans_le (mass_le_restriction hp hs hu (Finset.union_subset hq hsx) h), ?_⟩⟩
  exact quartet_branch hb hq hsx hne hd.symm fun a ha => (Finset.mem_filter.mp (hsub ha)).2

end Bicomb
