module

public import Bicomb.Averages

@[expose] public noncomputable section

namespace Bicomb
open scoped Classical

variable {p : Law} {x : Labels}

theorem small_root (p : Law) {x : Labels} (hx : x.card < 4) : bMass p x = 0 := by
  unfold bMass mass
  apply Finset.sum_eq_zero
  intro h hh
  have hn : ¬ branching x h := by
    rintro ⟨a, ha, _, hc, hd⟩
    rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp (Finset.mem_powerset.mp hh ha))] at hd
    omega
  simp [hn]

theorem side_outside (p : Law) {x : Labels} {i : ℕ}
    (hi : i < 2 ∨ x.card < i + 2) : sideMass p x i = 0 := by
  unfold sideMass expect
  apply Finset.sum_eq_zero
  intro h hh
  have e : (h.filter fun a => (x \ a) ∈ h ∧ 2 ≤ a.card ∧ 2 ≤ (x \ a).card ∧ a.card = i) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro a ha
    obtain ⟨ha, _, hc, hd, hi'⟩ := Finset.mem_filter.mp ha
    rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp (Finset.mem_powerset.mp hh ha))] at hd
    omega
  simp [sides, e]

theorem side_reflect (hsup : BicombSupport p) {x : Labels} (i : ℕ)
    (hi : 2 ≤ i) (hn : i + 2 ≤ x.card) : sideMass p x i = sideMass p x (x.card-i) := by
  refine expect_congr_rep hsup (Finset.card_pos.mp (by omega)) (fun h l r hr => ?_)
  rw [sides_eq hr, sides_eq hr, hr.size]
  split_ifs <;> first | omega | norm_num

/-- The profile records branching probabilities and expected numbers of
root children of each size on the label sets {0,...,n−1}. -/
def profileOf (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hsam : SamplingConsistent p) (hsup : BicombSupport p) : Profile where
  b n := bMass p (Finset.range n)
  u n := sideMass p (Finset.range n)
  bounds n := by
    by_cases h : n < 4
    · rw [small_root p (by simpa)]
      simp
    exact mass_bounds hp (Finset.card_pos.mp (by rw [Finset.card_range]; omega)) _
  small n hn := small_root p (by simpa)
  outside n i hi := side_outside p (by simpa using hi)
  symm n i hi hn := by simpa using side_reflect hsup (x := Finset.range n) i hi (by simpa)
  lose n hn := by simpa using averaged_loss he hsam hsup (x := Finset.range n) (by simpa)
  shift n i hi hn := by simpa using averaged_shift he hsam hsup (x := Finset.range n) i hi (by simpa)

theorem cherries_average (hp : ProbabilityLaw p) (hsup : BicombSupport p)
    (hn : 3 ≤ x.card) :
    (∑ c ∈ x.powersetCard 2, mass p x (fun h => c ∈ h)) = 1 + bMass p x := by
  have hx : x.Nonempty := Finset.card_pos.mp (by omega)
  have e := expect_congr_rep hsup hx
    (f := fun h => ∑ c ∈ x.powersetCard 2, if c ∈ h then (1 : ℝ) else 0)
    (g := fun h => 1 + branchValue x h) (fun _ _ _ hr => hr.cherry_count hn)
  rw [expect_sum p x _ (fun c h => if c ∈ h then 1 else 0)] at e
  rw [← (hp x hx).2.2, ← expect_branch]
  refine Eq.trans ?_ (Eq.trans e ?_)
  · refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun h _ => ?_
    by_cases hz : c ∈ h <;> simp [hz]
  · simp only [expect, mass, mul_add, mul_one, ↓reduceIte, Finset.sum_add_distrib]

theorem pair_implies_test (hpair : PairElimination p) (hn : 3 ≤ x.card) :
    RootPairTest p x := by
  intro c hc
  obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp hc
  have hlt : c ⊂ x := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => by
    rw [h] at hcard; omega⟩
  have he := (hpair x c hcard hlt).2
  have e := joint_average p x (x \ c) (branchValue (x \ c)) (fun h => c ∈ h)
  rw [← expect_branch]
  simp only [he, expect, mul_assoc, ← Finset.mul_sum] at e ⊢
  rw [← e]
  unfold mass
  refine Finset.sum_congr rfl fun h _ => ?_
  by_cases hc' : c ∈ h <;> by_cases hb : branching (x \ c) (restrictTree h (x \ c)) <;>
    simp [hc',hb,branchValue]

theorem survive_average (hsup : BicombSupport p) (hn : 3 ≤ x.card) :
    (∑ c ∈ x.powersetCard 2, mass p x (fun h => c ∈ h ∧
      branching (x \ c) (restrictTree h (x \ c)))) =
      2 * bMass p x - sideMass p x 2 - sideMass p x 3 := by
  have hx : x.Nonempty := Finset.card_pos.mp (by omega)
  have e := expect_congr_rep hsup hx
    (f := fun h => ∑ c ∈ x.powersetCard 2,
      if c ∈ h then branchValue (x \ c) (restrictTree h (x \ c)) else 0)
    (g := fun h => 2 * branchValue x h - sides 2 x h - sides 3 x h)
    (fun _ _ _ hr => hr.surviving_count hn)
  rw [expect_sum p x _ (fun c h => if c ∈ h then
      branchValue (x \ c) (restrictTree h (x \ c)) else 0)] at e
  rw [← expect_branch]
  refine Eq.trans ?_ (Eq.trans e ?_)
  · refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun h _ => ?_
    by_cases hc : c ∈ h <;> by_cases hb : branching (x \ c) (restrictTree h (x \ c)) <;>
      simp [hc,hb,branchValue]
  · simp only [expect, sideMass, mul_sub, Finset.sum_sub_distrib, mul_left_comm (p x _) 2,
      ← Finset.mul_sum]

theorem residual_zero (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hsam : SamplingConsistent p) (hsup : BicombSupport p)
    {n : ℕ} (hn : 6 ≤ n) (ht : RootPairTest p (Finset.range n)) :
    (profileOf hp he hsam hsup).residual n = 0 := by
  let x := Finset.range n
  have hn' : 3 ≤ x.card := by rw [Finset.card_range]; omega
  change 2 * bMass p x - sideMass p x 2 - sideMass p x 3 -
    (1 + bMass p x) * bMass p (Finset.range (n-2)) = 0
  rw [sub_eq_zero, ← survive_average hsup hn', ← cherries_average hp hsup hn', Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro c hc
  obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp hc
  rw [ht c hc, bMass_congr he (x := x \ c) (y := Finset.range (n-2)) (by
    rw [Finset.card_sdiff_of_subset hsub, hcard, Finset.card_range, Finset.card_range])]

end Bicomb
