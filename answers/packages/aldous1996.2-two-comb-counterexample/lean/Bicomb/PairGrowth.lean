module

public import Bicomb.DiscreteVariance
public import Bicomb.Outside
public import Bicomb.LeastFactor

@[expose] public noncomputable section
namespace Bicomb
open scoped Classical
variable {p : Law} {x y c : Labels}

private def enough (x : Labels) (m : ℕ) (h : Hierarchy) : Prop :=
  ∃ c ∈ candidates x m, leastOf {0,2} c h

private theorem enough_mass (p : Law) (x : Labels) (m : ℕ) :
    mass p x (enough x m) =
      ∑ c ∈ candidates x m, mass p x (leastOf {0,2} c) := by
  unfold mass
  rw [Finset.sum_comm (s := candidates x m)]
  refine Finset.sum_congr rfl fun h _ => ?_
  by_cases e : enough x m h
  · rw [ite_eq_left e]
    obtain ⟨c,hc,hl⟩ := e
    rw [Finset.sum_eq_single_of_mem c hc (by
      intro d _ hn
      exact ite_eq_right fun he => hn (leastOf_unique he hl)), ite_eq_left hl]
  · rw [ite_eq_right e]
    exact (Finset.sum_eq_zero fun c hc => ite_eq_right fun h => e ⟨c,hc,h⟩).symm

private theorem enough_point {h : Hierarchy} (hb : Binary x h) (m : ℕ) :
    (if ample x m h then (1:ℝ) else 0) +
      (∑ c ∈ candidates x m, if leastOf {0,2} c h then
        (cherries (restrictTree h (x \ c)) : ℝ) else 0) ≤
      if enough x m h then (cherries h : ℝ) else 0 := by
  by_cases e : enough x m h
  · rw [ite_eq_left e]
    obtain ⟨c,hc,hl⟩ := e
    rw [Finset.sum_eq_single_of_mem c hc (by
      intro d _ hn
      exact ite_eq_right fun he => hn (leastOf_unique he hl)), ite_eq_left hl]
    split
    · next ha =>
      obtain ⟨d,_,hd⟩ := ha
      have eq := leastOf_unique hd.2.2.2 hl
      subst d
      rw [add_comm]
      exact_mod_cast branch_cherries hb hd.2.2.1 hd.2.1
    · rw [zero_add]
      exact_mod_cast cherries_restrict hb Finset.sdiff_subset
  · have ha : ¬ ample x m h := by
      rintro ⟨c,hc,hl⟩
      exact e ⟨c,hc,hl.2.2.2⟩
    rw [ite_eq_right e, ite_eq_right ha, Finset.sum_eq_zero (fun c hc => ite_eq_right
      (fun hl => e ⟨c,hc,hl⟩)), zero_add]

private theorem least_mean (hp : ProbabilityLaw p) (hs : SamplingConsistent p)
    (hg : PairElimination p) (hcx : c ⊂ x) :
    expect p x (fun h => if leastOf {0,2} c h then
      (cherries (restrictTree h (x \ c)) : ℝ) else 0) =
    mass p x (leastOf {0,2} c) * meanCherries p (x \ c) := by
  let a : Labels := {0,2}
  have hr := Finset.sdiff_nonempty.mpr hcx.2
  have hle (t : Hierarchy) :
      mass p x (fun h => leastOf {0,2} c h ∧ restrictTree h (x \ c) = t) =
      mass p x (leastOf {0,2} c) * p (x \ c) t := by
    have e := project_least_at hp hs (a := a) (fun y _ ha => hg y a (by decide) ha)
      (by decide) hcx hr (Finset.Subset.refl _) (fun u => u = t)
    rw [hp.mass_at hr] at e
    exact e
  rw [joint_average p x (x \ c) (fun h => (cherries h : ℝ)) (leastOf {0,2} c)]
  simp only [hle,meanCherries,expect,mul_assoc,Finset.mul_sum]

private theorem ample_gain (hp : ProbabilityLaw p) (he : Exchangeable p) (hs : SamplingConsistent p)
    (hg : PairElimination p) (hx : x.Nonempty) (hy : y.Nonempty) :
    mass p x (ample x y.card) + mass p x (enough x y.card) * meanCherries p y ≤
      expect p x (fun h => if enough x y.card h then (cherries h : ℝ) else 0) := by
  apply le_trans _ (expect_le hp hx (fun _ hb => enough_point hb y.card))
  rw [expect_add, expect_sum p x (candidates x y.card)
    (fun c h => if leastOf {0,2} c h then (cherries (restrictTree h (x \ c)) : ℝ) else 0),
    enough_mass, Finset.sum_mul]
  refine add_le_add (le_of_eq ?_) (Finset.sum_le_sum fun c hc => ?_)
  · simp only [mass,expect,mul_ite,mul_one,mul_zero]
  obtain ⟨_,hlt,hsize⟩ := Finset.mem_filter.mp hc
  rw [least_mean hp hs hg hlt]
  exact mul_le_mul_of_nonneg_left (mean_mono hp he hs hy hsize) (mass_bounds hp hx _).1

theorem ample_variance (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hg : PairElimination p)
    (hy : y.Nonempty) (hn : 3*y.card ≤ x.card) :
    mass p x (ample x y.card) ≤ 7 * (meanCherries p x - meanCherries p y) := by
  have pos := Finset.card_pos.mpr hy
  have hx := Finset.card_pos.mp (by omega : 0 < x.card)
  have hle := sub_nonneg.mpr (mean_mono hp he hs hy (by omega : y.card ≤ x.card))
  have hbound := mul_le_mul_of_nonneg_right (mass_bounds hp hx (enough x y.card)).2 hle
  have h := (restricted_covariance hp hx (enough x y.card)).trans (variance_bound hp he hs hg hy hn)
  linarith [ample_gain hp he hs hg hx hy]

theorem pair_growth_step (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hg : PairElimination p)
    (hgir : 0 < p fiveLabels giraffe) (hy : y.Nonempty) (hx : 8 ≤ x.card)
    (hm : 4 * (y.card:ℝ) ≤ x.card * p fiveLabels giraffe) :
    meanCherries p y + p fiveLabels giraffe / 28 ≤ meanCherries p x := by
  let z := Finset.range x.card
  have hz : z.card = x.card := Finset.card_range _
  have bound := (mass_bounds hp (show fiveLabels.Nonempty by decide) (fun h => h = giraffe)).2
  rw [hp.mass_at (show fiveLabels.Nonempty by decide)] at bound
  have h : 4 * (y.card:ℝ) ≤ x.card := hm.trans (mul_le_of_le_one_right (by positivity) bound)
  have hn : 4 * y.card ≤ x.card := by exact_mod_cast h
  have hq : quartetLabels ⊆ z :=
    Finset.Subset.trans (show quartetLabels ⊆ Finset.range 8 by decide) (Finset.range_mono hx)
  have h := ample_probability hp he hs hq y.card (by omega) hgir (by rwa [hz])
  have h' := h.trans (ample_variance hp he hs hg hy (by omega : 3*y.card ≤ z.card))
  rw [mean_congr he ((show quartetLabels.Nonempty by decide).mono hq) hz] at h'
  linarith

end Bicomb
